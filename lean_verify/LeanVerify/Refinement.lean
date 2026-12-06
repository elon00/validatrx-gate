import LeanVerify.Correctness
namespace LeanVerify
def validatrx_gateInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (validatrx_gateMint validatrx_gateInit 2 (2 * validatrx_gateUnitCostWei)).isSome = true := by decide
example : validatrx_gateMint { validatrx_gateInit with locked := 2 } 1 validatrx_gateUnitCostWei = none := by decide
example : validatrx_gateAcceptOwner validatrx_gateInit 0 = none := by decide
end LeanVerify
