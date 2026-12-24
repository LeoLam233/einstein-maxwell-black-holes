import EINSTEIN_MAXWELL
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! True chart Einstein–Maxwell residuals depend on the local
metric/field germs. Apply on an open overlap, not a pointwise
agreement of two tensors at the attached root. -/
namespace EMClassification
open Set Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

private theorem converse_chart_partial_eqOn
    (f g : SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (Op:IsOpen O) (J:EqOn f g O)
    (x:SpaceTimeModel) (hx:x∈O) (i:Ix4) : chartPartial f x i=chartPartial g x i := by
  have H : f=ᶠ[𝓝 x]g := (show ∀ᶠ y in 𝓝 x,y∈O from Op.mem_nhds hx).mono (fun _ hy=>J hy)
  unfold chartPartial
  rw [H.fderiv_eq]

theorem converse_actual_electrovac_rewrites_same_open_overlap
    (g F g' F':Cov2) (O:Set SpaceTimeModel) (Op:IsOpen O)
    (G:EqOn g g' O) (E:EqOn F F' O)
    (x:SpaceTimeModel) (hx:x∈O) :
    EinsteinMaxwellAt g F x ↔ EinsteinMaxwellAt g' F' x := by
  have C (a b c:Ix4) : EqOn (fun z=>christoffel g z a b c) (fun z=>christoffel g' z a b c) O := by
    intro y hy
    have P (i j k:Ix4) : chartPartial (fun z=>g z i j) y k=
        chartPartial (fun z=>g' z i j) y k :=
      converse_chart_partial_eqOn _ _ O Op (fun _ hz=>congrArg (fun M=>M i j) (G hz)) y hy k
    unfold christoffel
    simp only [G hy,P]
  have R (i j:Ix4) : ricci g x i j=ricci g' x i j := by
    have P (i j k l:Ix4) : chartPartial (fun z=>christoffel g z i j k) x l=
        chartPartial (fun z=>christoffel g' z i j k) x l :=
      converse_chart_partial_eqOn _ _ O Op (C i j k) x hx l
    unfold ricci
    simp only [P,fun i j k=>C i j k hx]
  have S (i j:Ix4) : emStress g F x i j=emStress g' F' x i j := by
    unfold emStress raiseTwo
    rw [G hx,E hx]
  have H : EqOn (hodgeTwo g F) (hodgeTwo g' F') O := by
    intro z hz
    unfold hodgeTwo raiseTwo
    rw [G hz,E hz]
  have D (A B:Cov2) (J:EqOn A B O) (i j k:Ix4) :
      exteriorDerivative A x i j k=exteriorDerivative B x i j k := by
    have P (a b c:Ix4) : chartPartial (fun y=>A y a b) x c=
        chartPartial (fun y=>B y a b) x c :=
      converse_chart_partial_eqOn _ _ O Op (fun _ hz=>congrArg (fun M=>M a b) (J hz)) x hx c
    unfold exteriorDerivative
    rw [P,P,P]
  unfold EinsteinMaxwellAt
  simp only [R,S,D F F' E,D (hodgeTwo g F) (hodgeTwo g' F') H]

end
end EMClassification
#print axioms EMClassification.converse_actual_electrovac_rewrites_same_open_overlap
