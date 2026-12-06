import LeanVerify.Invariants
namespace LeanVerify
theorem validatrx_gate_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : validatrx_gateMint st amt val = none := by
  simp [validatrx_gateMint, hLock]

theorem validatrx_gate_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * validatrx_gateUnitCostWei) : validatrx_gateMint st amt val = none := by
  unfold validatrx_gateMint
  simp [Nat.not_le_of_lt hUnder]

theorem validatrx_gate_zero_owner_rejected (st : ContractState) :
    validatrx_gateAcceptOwner st 0 = none := by
  simp [validatrx_gateAcceptOwner]
end LeanVerify
