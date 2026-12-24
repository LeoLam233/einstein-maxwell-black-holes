import TOD4_TOD5_S1_ACTUAL_AN_ACHRONAL_TRUE_WRITTEN_SMOOTH_FACE_FORCES_ITS_OWN_WEAK_SPACELIKE_TANGENT_R3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 5600000 in
/-- A true smooth upper or lower face in a nonlinear
physical temporal product has nonnegative future conormal.
A direction with negative conormal could be moved by a
positive amount of the same timelike vertical into its
kernel; that vector would still be timelike, contradicting
the achronality of the genuine original horizon face. -/
theorem _root_.EMClassification.ClassificationInput.actualS1_true_non_linear_native_face_in_one_original_achronal_sheet_has_its_own_weak_future_conormal
    (H : ClassificationInput (M:=M) (S:=S)) (m : M)
    (F : (ℝ×SpaceModel)→SpaceTimeModel) (O : Set SpaceModel) (Oo : IsOpen O)
    (b : SpaceModel→ℝ) (bS : ContDiffOn ℝ ∞ b O)
    (Fs : ∀ y∈O,ContDiffAt ℝ ∞ F (b y,y))
    (Ft : ∀ y∈O,F (b y,y)∈(extChartAt STModel m).target)
    (A : Set M) (ach : ∀ x∈A,∀ y∈A,¬Chronological H.g H.timeDirection x y)
    (Fh : ∀ y∈O,(extChartAt STModel m).symm (F (b y,y))∈A)
    (x : SpaceModel) (X : x∈O) :
    let G := coordTensor H.g m
    let V := writtenTime H.timeDirection m
    let z := F (b x,x)
    let J := fderiv ℝ F (b x,x)
    ChartTimelike G V z (J (1,0)) →
      (∀ w,0≤chartB G z (J (fderiv ℝ b x w,w)) (J (fderiv ℝ b x w,w))) ∧
      ∀ v : ℝ×SpaceModel,ChartCausal G V z (J v)→0≤v.1-fderiv ℝ b x v.2 := by
  intro G V z J time
  let h (y : SpaceModel) : ℝ×SpaceModel := (b y,y)
  let f := F∘h
  have fS : ContDiffOn ℝ ∞ f O := by
    intro y Y
    have gS : ContDiffAt ℝ ∞ h y := (bS.contDiffAt (Oo.mem_nhds Y)).prodMk contDiffAt_id
    have SF : ContDiffAt ℝ ∞ F (h y) := Fs y Y
    have S' : ContDiffAt ℝ ∞ f y := SF.comp y gS
    exact S'.contDiffWithinAt
  have K : ChartCone G (extChartAt STModel m).target V :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
      H.timelike_direction m Subset.rfl
  have Z : z∈(extChartAt STModel m).target := Ft x X
  let b' := fderiv ℝ b x
  have t (v : SpaceModel) :
      fderiv ℝ f x v=J (b' v,v) := by
    let P := (fderiv ℝ b x).prod (ContinuousLinearMap.id ℝ SpaceModel)
    have D : HasFDerivAt h P x :=
      ((bS.contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id x)
    have gD : HasFDerivAt f (J.comp P) x :=
      ((Fs x X).differentiableAt (by simp)).hasFDerivAt.comp (f:=h) (g:=F) x D
    exact congrArg (fun L : SpaceModel→L[ℝ]SpaceTimeModel=>L v) gD.fderiv
  have metric (v : SpaceModel) : 0≤chartB G z (J (b' v,v)) (J (b' v,v)) := by
    have A := actualS1_the_real_smooth_native_face_in_an_achronal_closed_horizon_owns_its_weak_spacelike_tangent
      H m f O Oo fS (fun y Y=>Ft y Y) A ach Fh x X v
    rwa [t] at A
  refine ⟨metric,?_⟩
  intro v C
  by_contra! negative
  let a := b' v.2-v.1
  have a₀ : 0<a := sub_pos.mpr (sub_neg.mp negative)
  let e : ℝ×SpaceModel := (1,0)
  have eS : v+a•e=(b' v.2,v.2) := by
    apply Prod.ext
    · change v.1+a*1=b' v.2
      dsimp [a]
      ring
    · change v.2+a•(0:SpaceModel)=v.2
      simp
  let B := chartB G z
  have bsym : B (J e) (J v)=B (J v) (J e) := (K.metric _ Z).2.2 _ _
  have bv : B (J v) (J e)<0 := K.future_pair Z C time
  have bE : B (J e) (J e)<0 := time.1
  have qv : B (J v) (J v)≤0 := C.1
  have upper : B (J (v+a•e)) (J (v+a•e))<0 := by
    rw [J.map_add,J.map_smul]
    have split : B (J v+a•J e) (J v+a•J e)=
        B (J v) (J v)+a*B (J v) (J e)+a*B (J e) (J v)+a^2*B (J e) (J e) := by
      rw [B.map_add,B.map_smul,_root_.add_apply,_root_.smul_apply]
      rw [(B (J v)).map_add,(B (J e)).map_add,(B (J v)).map_smul,(B (J e)).map_smul]
      simp only [smul_eq_mul]
      ring
    rw [split,bsym]
    nlinarith only [qv,mul_neg_of_pos_of_neg a₀ bv,
      mul_neg_of_pos_of_neg a₀ (mul_neg_of_pos_of_neg a₀ bE)]
  rw [eS] at upper
  exact (not_lt_of_ge (metric v.2)) upper

end
end EMClassification.Tod4
#print axioms EMClassification.ClassificationInput.actualS1_true_non_linear_native_face_in_one_original_achronal_sheet_has_its_own_weak_future_conormal
