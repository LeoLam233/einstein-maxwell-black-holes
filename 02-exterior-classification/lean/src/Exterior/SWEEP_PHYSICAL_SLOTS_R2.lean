import STATIONARY_TRUE_PAIRING_READBACK
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- Actual physical velocity, read in the actual local chart at its event.
Both the stationary generator and the far-cut curve use this equality. -/
theorem actualChartVelocity_eq_fderiv (p : M) (c : ℝ → M) (t : ℝ)
    (hc : MDifferentiableAt RModel STModel c t)
    (hp : c t ∈ (extChartAt STModel p).source) :
    let e := extChartAt STModel p
    mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (c t) (velocity c t) =
      fderiv ℝ (fun s => e (c s)) t 1 := by
  let e := extChartAt STModel p
  have hech : c t ∈ (chartAt SpaceTimeModel p).source := by
    simpa only [extChartAt_source] using hp
  have he : MDifferentiableAt STModel 𝓘(ℝ, SpaceTimeModel) e (c t) :=
    mdifferentiableAt_extChartAt hech
  have hchain := congrArg (fun L : ℝ →L[ℝ] SpaceTimeModel => L 1) (mfderiv_comp t he hc)
  have hmodel : mfderiv RModel 𝓘(ℝ, SpaceTimeModel) (e ∘ c) t =
    fderiv ℝ (e ∘ c) t := mfderiv_eq_fderiv
  have hread := congrArg (fun L : ℝ →L[ℝ] SpaceTimeModel => L 1) hmodel
  exact hchain.symm.trans hread

theorem actualChartGenerator_eq_timeDerivative (φ : StationaryFlow M) (T : (x : M) → TVec x)
    (hgen : Generates φ T) (p x : M) (t : ℝ)
    (hp : φ.eval t x ∈ (extChartAt STModel p).source) :
    let e := extChartAt STModel p
    mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (φ.eval t x) (T (φ.eval t x)) =
      fderiv ℝ (fun s => e (φ.eval s x)) t 1 := by
  obtain ⟨hsm, hvel⟩ := hgen x
  have hd : MDifferentiableAt RModel STModel (fun s => φ.eval s x) t :=
    hsm.contMDiffAt.mdifferentiableAt (by simp)
  have h := actualChartVelocity_eq_fderiv p (fun s => φ.eval s x) t hd hp
  rw [hvel t] at h
  exact h

end EMClassification

open Set
open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The original generator direction, along a real curve in one chart, is
read from the time slice at s=0 of the same written stationary action. -/
theorem stationarySweep_generatorReadContinuousOn (φ : StationaryFlow M)
    (T : (x : M) → TVec x) (hgen : Generates φ T) (p : M) (c : ℝ → M)
    {J : Set ℝ} {U : Set (ℝ × SpaceTimeModel)} (hU : IsOpen U)
    (hc : ContinuousOn c J) (hchart : MapsTo c J (extChartAt STModel p).source)
    (hzero : MapsTo (fun t => (0, extChartAt STModel p (c t))) J U)
    (hG : ContDiffOn ℝ 1 (fun a : ℝ × SpaceTimeModel =>
      extChartAt STModel p (φ.eval a.1 ((extChartAt STModel p).symm a.2))) U) :
    let e := extChartAt STModel p
    ContinuousOn (fun t => mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (c t) (T (c t))) J := by
  let e := extChartAt STModel p
  let z : ℝ → SpaceTimeModel := fun t => e (c t)
  let G : ℝ × SpaceTimeModel → SpaceTimeModel := fun a => e (φ.eval a.1 (e.symm a.2))
  have hz : ContinuousOn z J := (continuousOn_extChartAt p).comp hc hchart
  have hpath : ContinuousOn (fun t => ((0 : ℝ),z t)) J :=
    (show ContinuousOn (fun _ : ℝ => (0 : ℝ)) J from continuous_const.continuousOn).prodMk hz
  refine ((jointChartDifferential_eval_continuousOn G hU hG (1,0)).comp hpath hzero).congr ?_
  intro t ht
  have hv := hzero ht
  have hdiff : DifferentiableAt ℝ G (0,z t) :=
    (hG.differentiableOn (by simp) (0,z t) hv).differentiableAt (hU.mem_nhds hv)
  have hp : φ.eval 0 (c t) ∈ e.source := by
    rw [φ.zero]
    exact hchart ht
  have hread := actualChartGenerator_eq_timeDerivative φ T hgen p (c t) 0 hp
  dsimp only at hread
  rw [φ.zero] at hread
  have hFunction : (fun b : ℝ => G (b,z t)) = (fun b : ℝ => e (φ.eval b (c t))) := by
    funext b
    change e (φ.eval b (e.symm (e (c t)))) = e (φ.eval b (c t))
    rw [e.left_inv (hchart ht)]
  have hh := congrArg (fun F : ℝ → SpaceTimeModel => fderiv ℝ F 0 1) hFunction
  exact hread.trans (hh.symm.trans (jointChartTimeDifferential_eq_slice G 0 1 (z t) hdiff))

/-- The original spatial leg's true velocity in the same chart. Only local
smoothness on a genuine open chart interval is required. -/
theorem stationarySweep_legReadContinuousOn (p : M) (c : ℝ → M) {J : Set ℝ}
    (hJ : IsOpen J) (hchart : MapsTo c J (extChartAt STModel p).source)
    (hc : ∀ t ∈ J, MDifferentiableAt RModel STModel c t)
    (hcurve : ContDiffOn ℝ 1 (fun t => extChartAt STModel p (c t)) J) :
    let e := extChartAt STModel p
    ContinuousOn (fun t => mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (c t) (velocity c t)) J := by
  have hatt := (hcurve.continuousOn_fderiv_of_isOpen hJ le_rfl).clm_apply
    (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (1 : ℝ)) J)
  refine hatt.congr ?_
  intro t ht
  exact actualChartVelocity_eq_fderiv p c t (hc t ht) (hchart ht)

end EMClassification

open Set
open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- On the same actual curve read both true tangent directions into one
actual chart. This is the exact continuity input for the finite sweep bounds. -/
theorem actualCurvePairing_continuousOn_of_two_reads (g : MetricField M)
    (hg : SmoothTwoTensor g) (p : M) (c : ℝ → M) (J : Set ℝ)
    (hc : ContinuousOn c J) (hchart : MapsTo c J (extChartAt STModel p).source)
    (W Z : (t : ℝ) → TVec (c t))
    (hw : ContinuousOn (fun t => mfderiv STModel 𝓘(ℝ,SpaceTimeModel)
      (extChartAt STModel p) (c t) (W t)) J)
    (hz : ContinuousOn (fun t => mfderiv STModel 𝓘(ℝ,SpaceTimeModel)
      (extChartAt STModel p) (c t) (Z t)) J) :
    ContinuousOn (fun t => g (c t) (W t) (Z t)) J := by
  let e := extChartAt STModel p
  let c₀ : ℝ → SpaceTimeModel := fun t => e (c t)
  let w₀ : ℝ → SpaceTimeModel := fun t => mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c t) (W t)
  let z₀ : ℝ → SpaceTimeModel := fun t => mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c t) (Z t)
  have hc₀ : ContinuousOn c₀ J := (continuousOn_extChartAt p).comp hc hchart
  have he : MapsTo c₀ J e.target := fun _ ht => e.map_source (hchart ht)
  refine (actualChartPairing_continuousOn g hg p c₀ w₀ z₀ J hc₀ he hw hz).congr ?_
  intro t ht
  change g (c t) (W t) (Z t) = g (e.symm (e (c t)))
    (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e (c t)) (w₀ t))
    (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e (c t)) (z₀ t))
  rw [e.left_inv (hchart ht)]
  have hW := physicalTangent_chart_right_inverse_at_source p (c t) (hchart ht) (W t)
  have hZ := physicalTangent_chart_right_inverse_at_source p (c t) (hchart ht) (Z t)
  exact (congrArg₂ (fun u v : TVec (c t) => g (c t) u v) hW hZ).symm

end EMClassification

open Set
open scoped Manifold

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

noncomputable def ClassificationInput.sweepPhysicalDirection
    (H : ClassificationInput (M:=M) (S:=S)) (c : ℝ → M) (i : Fin 3) (t : ℝ) : TVec (c t) :=
  Fin.cases (H.T (c t)) (Fin.cases (velocity c t) (fun _ => H.timeDirection (c t))) i

/-- All actual pairings of T, the original cut-leg velocity and the original
V are continuous along any smooth open part of that very leg. No added
continuity or compact uniform bound is required from the physical input. -/
theorem ClassificationInput.sweepPhysicalSlots_continuousOn
    (H : ClassificationInput (M:=M) (S:=S)) (c : ℝ → M) {J : Set ℝ}
    (hJ : IsOpen J) (hc : ContMDiffOn RModel STModel 1 c J) (i j : Fin 3) :
    ContinuousOn (fun t => H.g (c t) (H.sweepPhysicalDirection c i t)
      (H.sweepPhysicalDirection c j t)) J := by
  intro t₀ ht₀
  let p := c t₀
  let e := extChartAt STModel p
  let A := J ∩ c ⁻¹' e.source
  have hA : IsOpen A := hc.continuousOn.isOpen_inter_preimage hJ (isOpen_extChartAt_source p)
  have hAt : t₀ ∈ A := ⟨ht₀, mem_extChartAt_source p⟩
  have hchart : MapsTo c A e.source := fun _ ht => ht.2
  have hcA : ContMDiffOn RModel STModel 1 c A := hc.mono inter_subset_left
  have hdiff (t : ℝ) (ht : t ∈ A) : MDifferentiableAt RModel STModel c t :=
    (hcA.contMDiffAt (hA.mem_nhds ht)).mdifferentiableAt (by simp)
  let z : ℝ → SpaceTimeModel := fun t => e (c t)
  have hz : MapsTo z A e.target := fun _ ht => e.map_source (hchart ht)
  have hzC : ContinuousOn z A := (continuousOn_extChartAt p).comp hcA.continuousOn hchart
  have hzD : ContDiffOn ℝ 1 z A := by
    apply contMDiffOn_iff_contDiffOn.mp
    have he : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) 1 e e.source := by
      change ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) 1 (extChartAt STModel p) (extChartAt STModel p).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt (I := STModel) (x := p) (n := 1)
    exact he.comp hcA hchart
  let G : ℝ × SpaceTimeModel → M := fun a => H.flow.eval a.1 (e.symm a.2)
  let B : Set (ℝ × SpaceTimeModel) := univ ×ˢ e.target
  let U : Set (ℝ × SpaceTimeModel) := B ∩ G ⁻¹' e.source
  have hB : IsOpen B := isOpen_univ.prod (isOpen_extChartAt_target p)
  have hG0 : ContinuousOn G B := by
    have he : ContinuousOn (fun a : ℝ × SpaceTimeModel => e.symm a.2) B :=
      (continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn (fun _ ha => ha.2)
    exact H.flow_smooth.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk he)
  have hU : IsOpen U := hG0.isOpen_inter_preimage hB (isOpen_extChartAt_source p)
  have h0 : MapsTo (fun t => (0, z t)) A U := by
    intro t ht
    refine ⟨⟨mem_univ _, hz ht⟩, ?_⟩
    change H.flow.eval 0 (e.symm (e (c t))) ∈ e.source
    rw [H.flow.zero, e.left_inv (hchart ht)]
    exact hchart ht
  have hGU (a : ℝ × SpaceTimeModel) (ha : a ∈ U) :
      H.flow.eval a.1 (e.symm a.2) ∈ (chartAt SpaceTimeModel p).source := by
    have hh := ha.2
    change H.flow.eval a.1 (e.symm a.2) ∈ (extChartAt STModel p).source at hh
    simpa only [extChartAt_source] using hh
  have hG := stationary_written_joint_contDiffOn H.flow (H.flow_smooth.of_le (by simp))
    p p U (fun _ ha => ha.1.2) hGU
  have hT := stationarySweep_generatorReadContinuousOn H.flow H.T H.complete_generator
    p c hU hcA.continuousOn hchart h0 hG
  have hW := stationarySweep_legReadContinuousOn p c hA hchart hdiff hzD
  have hV : ContinuousOn (fun t => mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c t)
      (H.timeDirection (c t))) A := by
    refine ((H.direction_continuous p).comp hzC hz).congr ?_
    intro t ht
    change mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c t) (H.timeDirection (c t)) =
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm (e (c t)))
        (H.timeDirection (e.symm (e (c t))))
    rw [e.left_inv (hchart ht)]
  have hall (k : Fin 3) : ContinuousOn (fun t => mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c t)
      (H.sweepPhysicalDirection c k t)) A := by
    refine Fin.cases hT (fun l => ?_) k
    exact Fin.cases hW (fun _ => hV) l
  have hpair := actualCurvePairing_continuousOn_of_two_reads H.g H.g_smooth p c A hcA.continuousOn
    hchart (H.sweepPhysicalDirection c i) (H.sweepPhysicalDirection c j) (hall i) (hall j)
  exact ((hpair t₀ hAt).continuousAt (hA.mem_nhds hAt)).continuousWithinAt

end EMClassification

#print axioms EMClassification.actualChartVelocity_eq_fderiv
#print axioms EMClassification.actualChartGenerator_eq_timeDerivative
#print axioms EMClassification.stationarySweep_generatorReadContinuousOn
#print axioms EMClassification.stationarySweep_legReadContinuousOn
#print axioms EMClassification.actualCurvePairing_continuousOn_of_two_reads
#print axioms EMClassification.ClassificationInput.sweepPhysicalSlots_continuousOn
