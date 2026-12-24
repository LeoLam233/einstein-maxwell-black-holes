import integration_tod3.RecoveryRoundHessian
import integration_tod3.RecoveryActualRoundSphereStableFrame
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The manuscript's conformally flat Killing field is one affine
field on the same connected developing image. This is the actual
Fréchet Hessian, with the differentiated Killing equations and the
mixed symmetry proved from the real first jet. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric Tod4 SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_recovery_linear_map_zero_on_three_axes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : SpaceModel→L[ℝ]E) (axes : ∀ i : Ix3,L (endUnitAxis i)=0) :
    L=0 := by
  apply ContinuousLinearMap.ext
  intro x
  have T := congrArg L (sum_smul_endUnitAxis x)
  rw [map_sum] at T
  simp only [map_smul,axes,smul_zero,Finset.sum_const_zero] at T
  exact T.symm

def actualRecoveryFlatKillingSlot (X : SpaceModel→SpaceModel)
    (x : SpaceModel) (i j : Ix3) : ℝ :=
  (fderiv ℝ X x (endUnitAxis i)) j

theorem actual_recovery_SndFDeriv_flat_Killing_zero
    (X : SpaceModel→SpaceModel) (x : SpaceModel) (Xc : ContDiffAt ℝ 2 X x)
    (K : ∀ᶠ y in 𝓝 x,∀ i j : Ix3,actualRecoveryFlatKillingSlot X y i j+
      actualRecoveryFlatKillingSlot X y j i=0) :
    fderiv ℝ (fderiv ℝ X) x=0 := by
  let H := fderiv ℝ (fderiv ℝ X) x
  let J := actualRecoveryFlatKillingSlot X
  let F := fun i j k : Ix3=>(H (endUnitAxis i) (endUnitAxis j)) k
  have hs := Xc.isSymmSndFDerivAt (by simp)
  have sym (i j k : Ix3) : F i j k=F j i k := congrArg
    (fun v : SpaceModel=>v k) (hs.eq (endUnitAxis i) (endUnitAxis j))
  have Xd : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (Xc.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have E (i j k : Ix3) : (fderiv ℝ (fun y=>J y j k) x) (endUnitAxis i)=F i j k := by
    let L : (SpaceModel→L[ℝ]SpaceModel)→L[ℝ]ℝ :=
      (PiLp.proj 2 (fun _ : Ix3=>ℝ) k).comp (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis j))
    have D := (L.hasFDerivAt.comp x Xd.hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>J y j k) x=L.comp H at D
    rw [D]
    rfl
  have kill (i j k : Ix3) : F i j k+F i k j=0 := by
    have P : (fun y=>J y j k)=ᶠ[𝓝 x](fun y=> -J y k j) := K.mono (fun _ hy=>
      eq_neg_of_add_eq_zero_left (hy j k))
    have N : fderiv ℝ (fun y=>J y j k) x=fderiv ℝ (fun y=> -J y k j) x := P.fderiv_eq
    rw [fderiv_fun_neg (𝕜:=ℝ)] at N
    have Q := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) N
    rw [neg_apply,E,E] at Q
    linarith only [Q]
  have Z := flat_killing_second_jet_zero F sym kill
  apply actual_recovery_linear_map_zero_on_three_axes
  intro i
  apply actual_recovery_linear_map_zero_on_three_axes
  intro j
  ext k
  exact Z i j k

theorem actual_recovery_flat_Killing_is_same_affine
    (X : SpaceModel→SpaceModel) (O : Set SpaceModel) (Oo : IsOpen O)
    (Oc : IsPreconnected O) (x₀ : SpaceModel) (xO : x₀∈O)
    (Xc : ContDiffOn ℝ 2 X O)
    (K : ∀ x∈O,∀ i j : Ix3,actualRecoveryFlatKillingSlot X x i j+
      actualRecoveryFlatKillingSlot X x j i=0) :
    ∃ A : SpaceModel→L[ℝ]SpaceModel,∃ b : SpaceModel,
      A=fderiv ℝ X x₀ ∧
      (∀ i j : Ix3,(A (endUnitAxis i)) j+(A (endUnitAxis j)) i=0) ∧
      ∀ x∈O, X x=A x+b := by
  let A := fderiv ℝ X x₀
  have D : ContDiffOn ℝ 1 (fderiv ℝ X) O := Xc.fderiv_of_isOpen Oo (by norm_num)
  have DZ : O.EqOn (fderiv ℝ (fderiv ℝ X)) 0 := by
    intro x hx
    exact actual_recovery_SndFDeriv_flat_Killing_zero X x ((Xc x hx).contDiffAt (Oo.mem_nhds hx))
      ((Oo.eventually_mem hx).mono (fun y hy=>K y hy))
  have G (x : SpaceModel) (hx : x∈O) : fderiv ℝ X x=A :=
    Oo.is_const_of_fderiv_eq_zero Oc (D.differentiableOn one_ne_zero) DZ hx xO
  have Fd : DifferentiableOn ℝ X O := Xc.differentiableOn (by norm_num)
  have Ad : DifferentiableOn ℝ (fun x=>A x) O := A.differentiable.differentiableOn
  obtain ⟨b,H⟩ := Oo.exists_eq_add_of_fderiv_eq Oc Fd Ad (fun x hx=>by rw [G x hx,A.fderiv])
  exact ⟨A,b,rfl,K x₀ xO,H⟩

#print axioms actual_recovery_linear_map_zero_on_three_axes
#print axioms actual_recovery_SndFDeriv_flat_Killing_zero
#print axioms actual_recovery_flat_Killing_is_same_affine
end
end EMClassification.Tod3.Recovery

