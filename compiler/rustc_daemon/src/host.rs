use std::{fs, thread};
use std::io::BufReader;
use std::path::PathBuf;
use std::sync::atomic::AtomicBool;

use rustc_interface::Config;
use rustc_session::EarlyDiagCtxt;

use crate::DaemonCommand;
use crate::socket::Listener;

pub(crate) struct DaemonHost {
    pub daemon_path: PathBuf,
    pub listener: Listener,
}

impl DaemonHost {
    /// Will host the daemon, spawning a job using `spawn_job` whenever it receives a job.
    pub(crate) fn serve(
        self,
        using_internal_features: &'static AtomicBool,
        dcx: &mut EarlyDiagCtxt,
        spawn_job: impl Fn(Config) + Sync,
    ) {
        let spawn_job = &spawn_job;

        // Start serving requests
        thread::scope(|s| {
            loop {
                let mut client = match self.listener.accept() {
                    Ok((client, _)) => client,
                    Err(err) => {
                        dcx.early_fatal(format!("failed to accept new daemon socket connection: {err}"))
                    }
                };
                let job = match serde_json::from_reader(BufReader::new(&mut client)) {
                    Ok(DaemonCommand::Kill) => break,
                    Ok(DaemonCommand::Job(job)) => job,
                    Err(err) => dcx.early_fatal(format!("failed to deserialize daemon command: {err}")),
                };

                let config = job.into_config(using_internal_features, dcx);
                s.spawn(move || {
                    spawn_job(config);
                    drop(client);
                });
            }
        });
    }
}

impl Drop for DaemonHost {
    fn drop(&mut self) {
        _ = fs::remove_file(&self.daemon_path);
    }
}
