use std::path::Path;

pub fn snapshot_worker_python(repo: &Path, destination: &Path) {
    // Concurrent development must not change the producer halfway through a
    // source-bound test. Copy code only; no reports, configs, caches or studies.
    let mut modules = std::collections::BTreeMap::new();
    for package in [
        "tools",
        "tools/trades",
        "tools/runs",
        "tools/facts",
        "tools/comparison",
        "tools/experiments",
    ] {
        for entry in std::fs::read_dir(repo.join(package)).unwrap() {
            let path = entry.unwrap().path();
            if path.is_file() && path.extension().is_some_and(|extension| extension == "py") {
                modules.insert(path.clone(), std::fs::read(&path).unwrap());
            }
        }
    }
    for (path, bytes) in &modules {
        let target = destination.join(path.strip_prefix(repo).unwrap());
        std::fs::create_dir_all(target.parent().unwrap()).unwrap();
        std::fs::write(target, bytes).unwrap();
    }
    for (path, bytes) in modules {
        assert_eq!(
            std::fs::read(path).unwrap(),
            bytes,
            "worker source changed during snapshot"
        );
    }
}
