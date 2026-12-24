import TOD2_NORM_GAUSS_CODAZZI_R2
import TOD2_NORM_ACTUAL_RICCI_HAMILTONIAN_SLOTS

/-! Fully spatial Gauss slots of the same cut, read as covariance
in the actual attached frame. Also expose the actual normal slots
for the downstream Ricci completion; no Maxwell hypothesis here. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4050
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_actual_cut_Gauss_Hamiltonian_slots
    (G : Cov2) (j N : E→F) (L : E→E→E→E) (K : E→E→E→ℝ)
    (x : E) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (2+1) j x) (hN : DifferentiableAt ℝ N x)
    (hL : ∀U V,DifferentiableAt ℝ (fun y=>L y U V) x)
    (hK : ∀U V,DifferentiableAt ℝ (fun y=>K y U V) x)
    (split : ∀ᶠ y in 𝓝 x,∀U V,immersionSecond G j y U V=
      (fderiv ℝ j y) (L y U V)+K y U V • N y)
    (orth : ∀ᶠ y in 𝓝 x,∀U,chartB G (j y) (N y) (fderiv ℝ j y U)=0)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (N y) (N y)= -1)
    (u : Ix3→E) (a b c d : Ix3) :
    let J := fderiv ℝ j x
    let e : Ix4→F := Fin.cases (N x) (fun i=>J (u i))
    normActualHamiltonianCurvature G (j x) e a.succ b.succ c.succ d.succ=
      chartB G (j x) (J (normCutIntrinsicR L x (u a) (u b) (u d))) (J (u c))+
      K x (u b) (u d)*K x (u a) (u c)-K x (u a) (u d)*K x (u b) (u c) := by
  dsimp only
  simp only [normActualHamiltonianCurvature,normLowerCurvature,Fin.cases_succ]
  exact (norm_cut_gauss_and_codazzi_same_field G j N L K x (u a) (u b) (u d) (u c) M
    hj hN hL hK split orth unit).1


end
end EMClassification
#print axioms EMClassification.norm_actual_cut_Gauss_Hamiltonian_slots
