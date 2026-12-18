//! Paying an insurance premium, as `shared/spec` pays a need
//! (`Merrillfront/Simulator/Funding/Spec.lean`, `fund`): from a list of accounts in
//! order, each giving all it holds or what is still due, and reporting what
//! they cannot pay. The list is the account the policy picked, then every
//! other account that may pay a premium (`can_pay_premium`), by the shared
//! drain tier and then id, as a tax bill is paid. A premium realizes nothing.

#[cfg(test)]
mod tests {}
