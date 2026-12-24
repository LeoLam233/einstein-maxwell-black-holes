import integration_tod3.StationaryRankConnectionResponse
import integration_tod3.StationaryRicciVariation

/-! The two actual Ricci connection traces. In particular the
mixed rank trace removes the conformal Hessian rather than
leaving a symmetric second derivative as a source term. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section

def connectionTrace (J : Conn) : Cov := fun c=>∑ i,J i i c

theorem actual_covDConnection_trace (Γ J : Conn) (DJ : ConnJet) (d c : I) :
    (∑ i,covDConnection Γ J DJ d i i c) =
      (∑ i,DJ d i i c)-(∑ k,Γ k d c*connectionTrace J k) := by
  have X : (∑ i,∑ k, Γ i d k*J k i c)=(∑ i,∑ k,Γ k d i*J i k c) := Finset.sum_comm
  have Y : (∑ i,∑ k,Γ k d c*J i i k)=(∑ k,Γ k d c*connectionTrace J k) := by
    rw [Finset.sum_comm]
    simp only [connectionTrace,Finset.mul_sum]
  unfold covDConnection
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,X,Y]
  ring

def conformalDeltaSlot (G g : Cov₂) (dσ : Cov) (a b c : I) : ℝ :=
  ((if a=b then dσ c else 0)+(if a=c then dσ b else 0)-
    g b c*raise G dσ a)/2

theorem actual_conformal_trace_factor (G g : Cov₂) (dσ : Cov) (c : I)
    (hInv : (∑ a,g a c*raise G dσ a)=dσ c) :
    connectionTrace (conformalDeltaSlot G g dσ) c=2*dσ c := by
  unfold connectionTrace conformalDeltaSlot
  simp only [ite_true,tod_sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,hInv]
  simp [Finset.sum_const]
  ring

theorem actual_conformal_divergence (G g H : Cov₂) (b c : I) :
    (∑ a,conformalDeltaSlot G g (H a) a b c)=
      (H b c+H c b-g b c*(∑ a,raise G (H a) a))/2 := by
  unfold conformalDeltaSlot
  simp only [tod_sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  simp

theorem actual_conformal_hessian_cancellation (G g H : Cov₂) (b c : I)
    (Hsym : H b c=H c b) (mixedTrace : ℝ) (actualTrace : mixedTrace= -H c b) :
    (∑ a,conformalDeltaSlot G g (H a) a b c)-2*H c b-mixedTrace =
      -(∑ a,raise G (H a) a)/2*g b c := by
  rw [actual_conformal_divergence,Hsym,actualTrace]
  ring

#print axioms actual_covDConnection_trace
#print axioms actual_conformal_trace_factor
#print axioms actual_conformal_divergence
#print axioms actual_conformal_hessian_cancellation
end
end EMClassification.Tod3.StationaryRicci

