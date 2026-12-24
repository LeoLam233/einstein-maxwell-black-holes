import integration_tod3.StationaryCovariantProducts
import integration_tod3.StationaryActualConnectionDeriv

/-! Connection response to the same returned metric variation
h=σg+y⊗ζ+ζ⊗y. The covariant derivative cancels the background
metric jet, so exactly the manuscript C and conformal trace appear. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section

def covectorProduct (y ζ : Cov) : Cov₂ := fun i j=>y i*ζ j
def covectorProductJet (y ζ : Cov) (dy dζ : I→Cov) : I→Cov₂ :=
  fun d i j=>dy d i*ζ j+y i*dζ d j

theorem actual_covD_covector_product (Γ : Conn) (y ζ : Cov) (dy dζ : I→Cov) (d i j : I) :
    covDTwo Γ (covectorProduct y ζ) (covectorProductJet y ζ dy dζ) d i j =
      covDOne Γ y dy d i*ζ j+y i*covDOne Γ ζ dζ d j := by
  unfold covDTwo covDOne covectorProduct covectorProductJet
  simp only [mul_sub,sub_mul,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
  ring

def conformalPerturbation (σ : ℝ) (g : Cov₂) : Cov₂ := fun i j=>σ*g i j
def conformalPerturbationJet (σ : ℝ) (dσ : Cov) (g : Cov₂) (dg : I→Cov₂) : I→Cov₂ :=
  fun d i j=>dσ d*g i j+σ*dg d i j

theorem actual_covD_conformal_product (Γ : Conn) (σ : ℝ) (dσ : Cov) (g : Cov₂) (dg : I→Cov₂)
    (metric : ∀ d i j,covDTwo Γ g dg d i j=0) (d i j : I) :
    covDTwo Γ (conformalPerturbation σ g) (conformalPerturbationJet σ dσ g dg) d i j=dσ d*g i j := by
  have h := metric d i j
  unfold covDTwo at h ⊢
  unfold conformalPerturbation conformalPerturbationJet
  have H : (∑ k,(Γ k d i*(σ*g k j)+Γ k d j*(σ*g i k)))=
      σ*(∑ k,(Γ k d i*g k j+Γ k d j*g i k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [H]
  linear_combination σ*h

def covariantRankMetricJet (g Y Z : Cov₂) (y ζ dσ : Cov) : I→Cov₂ :=
  fun d i j=>dσ d*g i j+mixedMetricJet y ζ Y Z d i j

def conformalConnectionSlot (G g : Cov₂) (dσ : Cov) (a b c : I) : ℝ :=
  ∑ i,G a i*(dσ b*g i c+dσ c*g i b-dσ i*g b c)/2

theorem actual_rank_connection_from_covariant_jets (G g Y Z : Cov₂) (y ζ dσ : Cov)
    (Killing : ∀ i j,Y i j= -Y j i) (a b c : I) :
    (∑ i,G a i*lowerLinearLeviCivita (covariantRankMetricJet g Y Z y ζ dσ) i b c) =
      mixedConnection G y ζ Y Z a b c+conformalConnectionSlot G g dσ a b c := by
  have e (i : I) :
      lowerLinearLeviCivita (covariantRankMetricJet g Y Z y ζ dσ) i b c =
       mixedLowerConnection y ζ Y Z i b c+(dσ b*g i c+dσ c*g i b-dσ i*g b c)/2 := by
    unfold lowerLinearLeviCivita covariantRankMetricJet mixedLowerConnection mixedMetricJet
    ring
  simp only [e,mul_add,Finset.sum_add_distrib,mul_div_assoc,conformalConnectionSlot]
  have h := actual_mixed_connection G y ζ Y Z Killing a b c
  change (∑ i,G a i*mixedLowerConnection y ζ Y Z i b c)=_ at h
  rw [h]

#print axioms actual_covD_covector_product
#print axioms actual_covD_conformal_product
#print axioms actual_rank_connection_from_covariant_jets
end
end EMClassification.Tod3.StationaryRicci

