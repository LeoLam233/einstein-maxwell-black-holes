import DOC_ORIGINAL_STATIONARY_CHRONOLOGY
import STATIONARY_GENERATOR_PUSHFORWARD
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The true velocity of the actual stationary sweep of a true cut path.
The time component comes from the original `Generates` field and the spatial
component is the derivative of the same translate, not a coordinate override. -/
theorem velocity_stationary_sweep (φ : StationaryFlow M) (T : (x : M) → TVec x)
    (hgen : Generates φ T) (c : ℝ → M) (C t : ℝ)
    (hc : MDifferentiableAt RModel STModel c t)
    (hF : MDifferentiableAt (RModel.prod STModel) STModel
      (fun a : ℝ × M => φ.eval a.1 a.2) (C*t,c t)) :
    velocity (fun s => φ.eval (C*s) (c s)) t =
      C • T (φ.eval (C*t) (c t)) + mfderiv STModel STModel (φ.eval (C*t)) (c t) (velocity c t) := by
  let a : ℝ → ℝ := fun s => C*s
  let path : ℝ → ℝ × M := fun s => (a s,c s)
  let F : ℝ × M → M := fun q => φ.eval q.1 q.2
  have haD : HasDerivAt a C t := by
    simpa only [a,id_eq,mul_one] using (hasDerivAt_id t).const_mul C
  have ha : MDifferentiableAt RModel RModel a t :=
    mdifferentiableAt_iff_differentiableAt.mpr haD.differentiableAt
  have hp : MDifferentiableAt RModel (RModel.prod STModel) path t := ha.prodMk hc
  have ha₁ : mfderiv RModel RModel a t (show TangentSpace RModel t from (1:ℝ)) =
      (show TangentSpace RModel (a t) from C) := by
    rw [mfderiv_eq_fderiv, haD.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ C
  have hpair : mfderiv RModel (RModel.prod STModel) path t (show TangentSpace RModel t from (1:ℝ)) =
      (show TangentSpace (RModel.prod STModel) (path t) from (C,velocity c t)) := by
    have hf := mfderiv_prodMk ha hc
    change mfderiv RModel (RModel.prod STModel) (fun s => (a s,c s)) t
      (show TangentSpace RModel t from (1:ℝ)) = _
    rw [hf]
    change (mfderiv RModel RModel a t (show TangentSpace RModel t from (1:ℝ)),velocity c t) = _
    rw [ha₁]
    rfl
  let At := mfderiv RModel STModel (fun s => φ.eval s (c t)) (C*t)
  have htime : At (show TangentSpace RModel (C*t) from (1:ℝ)) = T (φ.eval (C*t) (c t)) :=
    (hgen (c t)).2 (C*t)
  have htimeC : At (show TangentSpace RModel (C*t) from C) = C • T (φ.eval (C*t) (c t)) := by
    have hlin := At.map_smul C (show TangentSpace RModel (C*t) from (1:ℝ))
    have hunit : C • (show TangentSpace RModel (C*t) from (1:ℝ)) =
        (show TangentSpace RModel (C*t) from C) := by
      change C * (1:ℝ) = C
      exact mul_one _
    rw [hunit,htime] at hlin
    exact hlin
  change mfderiv RModel STModel (F ∘ path) t (show TangentSpace RModel t from (1:ℝ)) = _
  rw [mfderiv_comp t hF hp,ContinuousLinearMap.comp_apply,hpair]
  have hsplit := mfderiv_prod_eq_add_comp hF
  rw [hsplit]
  change At (show TangentSpace RModel (C*t) from C) +
    mfderiv STModel STModel (φ.eval (C*t)) (c t) (velocity c t) = _
  rw [htimeC]

end EMClassification

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual stationary generator remains future timelike along the same
original far orbit, without asking for an all-time far-chart hypothesis. -/
theorem ClassificationInput.futureGeneratorOnOriginalTailOrbit
    (H : ClassificationInput (M:=M) (S:=S)) {x : M}
    (hx : x ∈ endTail H.selectedEnd.ι H.R) (t : ℝ) :
    FutureTimelike H.g H.timeDirection (H.flow.eval t x) (H.T (H.flow.eval t x)) := by
  have hzero : FutureTimelike H.g H.timeDirection x (H.T x) := by
    obtain ⟨X, hX, rfl⟩ := hx
    exact H.future_tail X hX
  have hφ : MDifferentiableAt STModel STModel (H.flow.eval t) x :=
    (H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have h := H.stationary_futureTimelike t x (H.T x) hzero
  rw [stationaryGenerator_pushforward H.flow H.T H.complete_generator t x hφ] at h
  exact h

/-- The actual line in D∞ chosen by an original far event. Its value is the
original φ evaluation, not a curve reselected from a causal certificate. -/
def ClassificationInput.originalTailStationaryLine
    (H : ClassificationInput (M:=M) (S:=S)) (x : M)
    (hx : x ∈ endTail H.selectedEnd.ι H.R) (t : ℝ) : H.outside :=
  H.actualDOCLine x hx (H.futureGeneratorOnOriginalTailOrbit hx) t

@[simp] theorem ClassificationInput.originalTailStationaryLine_val
    (H : ClassificationInput (M:=M) (S:=S)) (x : M)
    (hx : x ∈ endTail H.selectedEnd.ι H.R) (t : ℝ) :
    (H.originalTailStationaryLine x hx t).val = H.flow.eval t x := rfl

end EMClassification

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Physical chronological sweep of a true cut path, with the tangent
dominance estimate supplied on that same original compact path. -/
theorem ClassificationInput.actual_sweep_timelikePiece (H : ClassificationInput (M:=M) (S:=S))
    (c : ℝ → M) (C : ℝ) (hcont : ContinuousOn c (Set.Icc (0:ℝ) 1))
    (hc : ∀ t ∈ Set.Ioo (0:ℝ) 1, MDifferentiableAt RModel STModel c t)
    (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      FutureTimelike H.g H.timeDirection (c t) (C • H.T (c t) + velocity c t)) :
    TimelikePiece H.g H.timeDirection (c 0) (H.flow.eval C (c 1)) := by
  let F : ℝ × M → M := fun q => H.flow.eval q.1 q.2
  let a : ℝ → ℝ := fun t => C*t
  let path : ℝ → ℝ × M := fun t => (a t,c t)
  have haC : Continuous a := continuous_const.mul continuous_id
  have hpath : ContinuousOn path (Set.Icc (0:ℝ) 1) := haC.continuousOn.prodMk hcont
  refine ⟨F ∘ path, ?_, ?_, H.flow_smooth.continuous.comp_continuousOn hpath, ?_⟩
  · simp [F,path,a,H.flow.zero]
  · simp [F,path,a]
  · intro t ht
    have haD : HasDerivAt a C t := by
      simpa only [a,id_eq,mul_one] using (hasDerivAt_id t).const_mul C
    have ha : MDifferentiableAt RModel RModel a t :=
      mdifferentiableAt_iff_differentiableAt.mpr haD.differentiableAt
    have hd : MDifferentiableAt (RModel.prod STModel) STModel F (C*t,c t) :=
      H.flow_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hφ : MDifferentiableAt STModel STModel (H.flow.eval (C*t)) (c t) :=
      (H.metric_stationary (C*t)).1.contMDiffAt.mdifferentiableAt (by simp)
    refine ⟨hd.comp t (ha.prodMk (hc t ht)), ?_⟩
    have hvel := velocity_stationary_sweep H.flow H.T H.complete_generator c C t (hc t ht) hd
    change FutureTimelike H.g H.timeDirection (H.flow.eval (C*t) (c t))
      (velocity (fun s => H.flow.eval (C*s) (c s)) t)
    rw [hvel,← stationaryGenerator_pushforward H.flow H.T H.complete_generator (C*t) (c t) hφ]
    simpa only [map_add,map_smul] using
      H.stationary_futureTimelike (C*t) (c t) (C • H.T (c t) + velocity c t) (hp t ht)

/-- Add the travel times of two true chronological legs via the same
complete stationary flow. This is the composition that turns the four
actual polygon legs into a single stationarily translated endpoint. -/
theorem ClassificationInput.concat_stationary_legs (H : ClassificationInput (M:=M) (S:=S))
    {p q r : M} (a b : ℝ)
    (h₁ : Chronological H.g H.timeDirection p (H.flow.eval a q))
    (h₂ : Chronological H.g H.timeDirection q (H.flow.eval b r)) :
    Chronological H.g H.timeDirection p (H.flow.eval (a+b) r) := by
  have h := H.stationary_chronological a h₂
  rw [← H.flow.add a b r] at h
  exact h₁.trans h

end EMClassification

#print axioms EMClassification.velocity_stationary_sweep
#print axioms EMClassification.ClassificationInput.futureGeneratorOnOriginalTailOrbit
#print axioms EMClassification.ClassificationInput.originalTailStationaryLine_val
#print axioms EMClassification.ClassificationInput.actual_sweep_timelikePiece
#print axioms EMClassification.ClassificationInput.concat_stationary_legs
