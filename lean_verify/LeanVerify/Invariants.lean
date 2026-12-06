import LeanVerify.Transitions
namespace LeanVerify
def validatrx_gateSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= validatrx_gateMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
