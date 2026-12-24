import integration_tod3.StationaryRankConnectionDivergence
import integration_tod3.StationaryConnectionTrace

/-! Covariant derivative of the conformal connection term. The
two Christoffel terms on the identity endomorphism cancel
exactly; metric compatibility eliminates every derivative of
the metric or its inverse on the remaining vector slot. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section

def connectionIdentity : I→I→ℝ := fun a b=>if a=b then 1 else 0

theorem covD_connectionIdentity (Γ : Conn) (d a b : I) :
    covDEndomorphism Γ connectionIdentity (fun _ _ _=>0) d a b=0 := by
  unfold covDEndomorphism connectionIdentity
  simp only [Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,sub_self,add_zero]

theorem actual_conformal_covariant_jet
    (Γ : Conn) (g : Cov₂) (dg : I→Cov₂) (dσ U : Cov)
    (ddσ : I→Cov) (dU : I→Cov) (d a b c : I)
    (metric : ∀ d i j,covDTwo Γ g dg d i j=0) (G : Cov₂)
    (raiseRead : ∀ d a,covDContravector Γ U dU d a=raise G (covDOne Γ dσ ddσ d) a) :
    covDConnection Γ
      (fun a b c=>(connectionIdentity a b*dσ c+connectionIdentity a c*dσ b-U a*g b c)/2)
      (fun d a b c=>(connectionIdentity a b*ddσ d c+connectionIdentity a c*ddσ d b
         -(dU d a*g b c+U a*dg d b c))/2) d a b c =
      conformalDeltaSlot G g (covDOne Γ dσ ddσ d) a b c := by
  let M := endomorphismOneSlot connectionIdentity dσ
  let dM := endomorphismOneJet connectionIdentity (fun _ _ _=>0) dσ ddσ
  let N := vectorTensorSlot U g
  let dN := vectorTensorJet U dU g dg
  have h :
    covDConnection Γ (fun a b c=>(M a b c+M a c b-N a b c)/2)
      (fun d a b c=>(dM d a b c+dM d a c b-dN d a b c)/2) d a b c =
    (covDConnection Γ M dM d a b c+
      covDConnection Γ M dM d a c b-covDConnection Γ N dN d a b c)/2 := by
    unfold covDConnection
    have hs (k : I) :
      Γ a d k*((M k b c+M k c b-N k b c)/2)
      -Γ k d b*((M a k c+M a c k-N a k c)/2)
      -Γ k d c*((M a b k+M a k b-N a b k)/2) =
        ((Γ a d k*M k b c-Γ k d b*M a k c-Γ k d c*M a b k)+
         (Γ a d k*M k c b-Γ k d c*M a k b-Γ k d b*M a c k)-
         (Γ a d k*N k b c-Γ k d b*N a k c-Γ k d c*N a b k))/2 := by ring
    simp only [hs,tod_sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  have hM : dM=(fun d a b c=>connectionIdentity a b*ddσ d c) := by
    funext d a b c
    simp only [dM,endomorphismOneJet,zero_mul,zero_add]
  rw [hM] at h
  change covDConnection Γ (fun a b c=>(M a b c+M a c b-N a b c)/2)
    (fun d a b c=>(connectionIdentity a b*ddσ d c+connectionIdentity a c*ddσ d b-
      dN d a b c)/2) d a b c=_
  rw [h,←hM]
  unfold M dM N dN
  simp only [actual_covD_endomorphism_one_product,covD_connectionIdentity,zero_mul,zero_add,
    actual_covD_vector_tensor_product,metric,mul_zero,add_zero,raiseRead]
  unfold conformalDeltaSlot connectionIdentity
  by_cases ab : a=b <;> by_cases ac : a=c <;> simp [ab,ac,mul_comm]

theorem actual_covDConnection_add (Γ C E : Conn) (dC dE : ConnJet) (d a b c : I) :
    covDConnection Γ (fun a b c=>C a b c+E a b c)
      (fun d a b c=>dC d a b c+dE d a b c) d a b c =
      covDConnection Γ C dC d a b c+covDConnection Γ E dE d a b c := by
  unfold covDConnection
  have h (k : I) : Γ a d k*(C k b c+E k b c)-Γ k d b*(C a k c+E a k c)-Γ k d c*(C a b k+E a b k) =
      (Γ a d k*C k b c-Γ k d b*C a k c-Γ k d c*C a b k)+
      (Γ a d k*E k b c-Γ k d b*E a k c-Γ k d c*E a b k) := by ring
  simp only [h,Finset.sum_add_distrib]
  ring

theorem actual_rank_connection_shape
    (G Y Z : Cov₂) (y ζ T : Cov) (a b c : I)
    (hT : ∀ a,raise G y a=T a) :
    mixedConnection G y ζ Y Z a b c =
      mixedShape (vectorTensorSlot T (halfsym Z)) (endomorphismOneSlot (fun a b=>raise G (Y b) a) ζ)
        (endomorphismOneSlot (fun a b=>raise G (exd Z b) a) y) a b c := by
  change _ = T a*halfsym Z b c+(raise G (Y b) a)*ζ c+(raise G (Y c) a)*ζ b+
    ((raise G (exd Z b) a)*y c+(raise G (exd Z c) a)*y b)/2
  rw [←hT a]
  unfold mixedConnection mixedCovConnection
  calc
    _ = ∑ i,((G a i*y i)*halfsym Z b c+(G a i*Y b i)*ζ c+(G a i*Y c i)*ζ b+
        ((G a i*exd Z b i)*y c+(G a i*exd Z c i)*y b)/2) := by
      unfold raise
      apply Finset.sum_congr rfl; intro k _
      ring
    _ = _ := by
      change _ = (∑ i,G a i*y i)*halfsym Z b c+(∑ i,G a i*Y b i)*ζ c+(∑ i,G a i*Y c i)*ζ b+
        ((∑ i,G a i*exd Z b i)*y c+(∑ i,G a i*exd Z c i)*y b)/2
      simp only [Finset.sum_add_distrib,tod_sum_div,Finset.sum_mul]

#print axioms covD_connectionIdentity
#print axioms actual_conformal_covariant_jet
#print axioms actual_covDConnection_add
#print axioms actual_rank_connection_shape
end
end EMClassification.Tod3.StationaryRicci

