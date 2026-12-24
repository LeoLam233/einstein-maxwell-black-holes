import integration_tod3.StationaryRicciCovDerivative

/-! Product rules for covariant differentiation in the genuine
(1,2)-connection variation. Each differentiated slot has its
own actual chart jet, so the S/B/Ricci cancellation receives
the product of the same Γ, T, ζ, and dy data. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section

def covDContravector (Γ : Conn) (u : Cov) (du : I→Cov) (d a : I) : ℝ :=
  du d a+(∑ k,Γ a d k*u k)

def covDOne (Γ : Conn) (ω : Cov) (dω : I→Cov) (d a : I) : ℝ :=
  dω d a-(∑ k,Γ k d a*ω k)

def covDTwo (Γ : Conn) (S : Cov₂) (dS : I→Cov₂) (d b c : I) : ℝ :=
  dS d b c-(∑ k,(Γ k d b*S k c+Γ k d c*S b k))

def covDEndomorphism (Γ : Conn) (A : I→I→ℝ) (dA : I→I→I→ℝ) (d a b : I) : ℝ :=
  dA d a b+∑ k,(Γ a d k*A k b-Γ k d b*A a k)

def vectorTensorSlot (T : Cov) (S : Cov₂) : Conn := fun a b c=>T a*S b c
def vectorTensorJet (T : Cov) (dT : I→Cov) (S : Cov₂) (dS : I→Cov₂) : ConnJet :=
  fun d a b c=>dT d a*S b c+T a*dS d b c

theorem actual_covD_vector_tensor_product (Γ : Conn) (T : Cov) (dT : I→Cov)
    (S : Cov₂) (dS : I→Cov₂) (d a b c : I) :
    covDConnection Γ (vectorTensorSlot T S) (vectorTensorJet T dT S dS) d a b c =
      covDContravector Γ T dT d a*S b c+T a*covDTwo Γ S dS d b c := by
  unfold covDConnection vectorTensorSlot vectorTensorJet covDContravector covDTwo
  simp only [add_mul,mul_sub,Finset.sum_mul,Finset.mul_sum]
  have h :
      (∑ k,(Γ a d k*(T k*S b c)-Γ k d b*(T a*S k c)-Γ k d c*(T a*S b k))) =
      ∑ k,(Γ a d k*T k*S b c-T a*(Γ k d b*S k c+Γ k d c*S b k)) := by
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [h,Finset.sum_sub_distrib]
  ring

def endomorphismOneSlot (A : I→I→ℝ) (ω : Cov) : Conn := fun a b c=>A a b*ω c
def endomorphismOneJet (A : I→I→ℝ) (dA : I→I→I→ℝ) (ω : Cov) (dω : I→Cov) :
    ConnJet := fun d a b c=>dA d a b*ω c+A a b*dω d c

theorem actual_covD_endomorphism_one_product (Γ : Conn)
    (A : I→I→ℝ) (dA : I→I→I→ℝ) (ω : Cov) (dω : I→Cov) (d a b c : I) :
    covDConnection Γ (endomorphismOneSlot A ω) (endomorphismOneJet A dA ω dω) d a b c =
      covDEndomorphism Γ A dA d a b*ω c+A a b*covDOne Γ ω dω d c := by
  unfold covDConnection endomorphismOneSlot endomorphismOneJet covDEndomorphism covDOne
  simp only [add_mul,mul_sub,Finset.sum_mul,Finset.mul_sum]
  have h :
      (∑ k,(Γ a d k*(A k b*ω c)-Γ k d b*(A a k*ω c)-Γ k d c*(A a b*ω k))) =
      ∑ k,((Γ a d k*A k b-Γ k d b*A a k)*ω c-A a b*(Γ k d c*ω k)) := by
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [h,Finset.sum_sub_distrib]
  ring

theorem actual_covDConnection_lower_slots_swap (Γ J : Conn) (DJ : ConnJet) (d a b c : I) :
    covDConnection Γ (fun a b c=>J a c b) (fun d a b c=>DJ d a c b) d a b c =
      covDConnection Γ J DJ d a c b := by
  unfold covDConnection
  congr 1
  apply Finset.sum_congr rfl; intro k _
  ring

#print axioms actual_covD_vector_tensor_product
#print axioms actual_covD_endomorphism_one_product
#print axioms actual_covDConnection_lower_slots_swap
end
end EMClassification.Tod3.StationaryRicci

