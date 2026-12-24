import TOD6_ACTUAL_HORIZON_CLOSED_STATIONARY_GERM
import TOD6_HORIZON_ACTUAL_CORNER_COMMON_PHYSICAL_KERNEL_TANGENT
import DOC_SWEEP_PHYSICAL_SLOTS_R2
import GEODESIC_ACTUAL_NORMAL_ENERGY

/-! Differentiate the stationary flow of the *original* Killing generator
inside the two actual closed chronological frontiers. At a compact corner
with true transverse lips this puts it in the real common edge tangent, so
the normal of any actual spanning maximal section has zero original lapse. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem rest_mass_actual_past_chrono_frontier_preserved
    (H : ClassificationInput (M:=M) (S:=S)) (t : ℝ) {p : M} (hp : p∈H.HminusClosed) :
    H.flow.eval t p∈H.HminusClosed := by
  have pre : H.flow.eval t ⁻¹' chronoFuture H.g H.timeDirection H.saturatedEnd=
      chronoFuture H.g H.timeDirection H.saturatedEnd := by
    ext p
    change (∃ a∈H.saturatedEnd,Chronological H.g H.timeDirection a (H.flow.eval t p)) ↔
      (∃ a∈H.saturatedEnd,Chronological H.g H.timeDirection a p)
    constructor
    · rintro ⟨a,ha,h⟩
      have L := H.stationary_chronological (-t) h
      rw [← H.flow.add,neg_add_cancel,H.flow.zero] at L
      exact ⟨_,saturation_stable H.flow _ ha (-t),L⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨_,saturation_stable H.flow _ ha t,H.stationary_chronological t h⟩
  let e := H.actualStationaryHomeomorph t
  change p∈e ⁻¹' frontier (chronoFuture H.g H.timeDirection H.saturatedEnd)
  rw [e.preimage_frontier]
  have E : e ⁻¹' chronoFuture H.g H.timeDirection H.saturatedEnd=
      chronoFuture H.g H.timeDirection H.saturatedEnd := pre
  rw [E]
  exact hp

theorem rest_mass_actual_original_T_in_both_corner_conormal_kernels
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (hp : p∈H.HplusClosed) (hm : p∈H.HminusClosed)
    (L : (ℝ×SpaceModel)≃L[ℝ] SpaceTimeModel) (b₁ b₂ : SpaceModel→ℝ)
    (f₁ : DifferentiableAt ℝ b₁ 0) (f₂ : DifferentiableAt ℝ b₂ 0)
    (read : ∀ᶠ a : ℝ×SpaceModel in 𝓝 0,
      let e := extChartAt STModel p
      let x := e.symm (e p+L a)
      (x∈H.HplusClosed↔a.1=b₁ a.2) ∧ (x∈H.HminusClosed↔a.1=b₂ a.2)) :
    let K := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) (extChartAt STModel p) p (H.T p)
    originalCornerAmbientConormal L (fderiv ℝ b₁ 0) K=0 ∧
    originalCornerAmbientConormal L (fderiv ℝ b₂ 0) K=0 := by
  intro K
  let e := extChartAt STModel p
  let c : ℝ→M := fun t=>H.flow.eval t p
  let w : ℝ→ℝ×SpaceModel := fun t=>L.symm (e (c t)-e p)
  have c0 : c 0=p := H.flow.zero p
  have hc : MDifferentiableAt RModel STModel c 0 :=
    (H.complete_generator p).1.contMDiffAt.mdifferentiableAt (by simp)
  have hSource : c 0∈e.source := by rw [c0]; exact mem_extChartAt_source p
  have hChart : MDifferentiableAt STModel 𝓘(ℝ,SpaceTimeModel) e (c 0) := by
    apply mdifferentiableAt_extChartAt
    change c 0∈(extChartAt STModel p).source at hSource
    simpa only [extChartAt_source] using hSource
  have hE : DifferentiableAt ℝ (e ∘ c) 0 := (hChart.comp 0 hc).differentiableAt
  have hK := actualChartVelocity_eq_fderiv p c 0 hc hSource
  change mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c 0) (velocity c 0)=fderiv ℝ (e ∘ c) 0 1 at hK
  rw [(H.complete_generator p).2 0,c0] at hK
  have hK' : fderiv ℝ (e ∘ c) 0 1=K := by
    have A : H.flow.eval 0 p=p := H.flow.zero p
    have B := congrArg (fun y : M=>(H.T y : SpaceTimeModel)) A
    have E : K=fderiv ℝ (e ∘ c) 0 1 :=
      (congrArg (fun v : SpaceTimeModel=>mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e p v) B.symm).trans hK
    exact E.symm
  have W0 : w 0=0 := by simp [w,c0]
  have D : HasDerivAt w (L.symm K) 0 := by
    have hEd : HasDerivAt (e ∘ c) (fderiv ℝ (e ∘ c) 0 1) 0 := hE.hasDerivAt
    have R := L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hEd.sub_const (e p))
    rw [hK'] at R
    exact R
  have hS : ∀ᶠ t in 𝓝 (0:ℝ),c t∈e.source :=
    hc.continuousAt.tendsto.eventually ((isOpen_extChartAt_source p).mem_nhds hSource)
  have wd : Tendsto w (𝓝 0) (𝓝 0) := by
    have E := D.continuousAt.tendsto
    rwa [W0] at E
  have both : ∀ᶠ t in 𝓝 (0:ℝ),(w t).1=b₁ (w t).2 ∧ (w t).1=b₂ (w t).2 := by
    filter_upwards [wd.eventually read,hS] with t ht hs
    have q : e.symm (e p+L (w t))=c t := by
      unfold w
      rw [L.apply_symm_apply,add_comm (e p),sub_add_cancel,e.left_inv hs]
    change (e.symm (e p+L (w t))∈H.HplusClosed↔_) ∧
      (e.symm (e p+L (w t))∈H.HminusClosed↔_) at ht
    rw [q] at ht
    exact ⟨ht.1.mp (H.actual_Hplus_closed_stationary t hp),
      ht.2.mp (rest_mass_actual_past_chrono_frontier_preserved H t hm)⟩
  have P (b : SpaceModel→ℝ) (h : DifferentiableAt ℝ b 0)
      (pr : ∀ᶠ t in 𝓝 (0:ℝ),(w t).1=b (w t).2) :
      originalCornerAmbientConormal L (fderiv ℝ b 0) K=0 := by
    have hb : HasFDerivAt b (fderiv ℝ b 0) (w 0).2 := by rw [W0]; exact h.hasFDerivAt
    have x' : HasDerivAt (fun t=>(w t).1) (L.symm K).1 0 := D.fst
    have y' : HasDerivAt (fun t=>(w t).2) (L.symm K).2 0 := D.snd
    have E := (hb.comp_hasDerivAt 0 y').congr_of_eventuallyEq pr
    exact sub_eq_zero.mpr (x'.unique E)
  exact ⟨P b₁ f₁ (both.mono (fun _ h=>h.1)),P b₂ f₂ (both.mono (fun _ h=>h.2))⟩

theorem rest_mass_actual_compact_corner_original_lapse_zero
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (hp : p∈H.HplusClosed) (hm : p∈H.HminusClosed)
    (L : (ℝ×SpaceModel)≃L[ℝ] SpaceTimeModel)
    (J : (B×ℝ)≃L[ℝ] SpaceModel) (dt dz : B→L[ℝ] ℝ)
    (b₁ b₂ : SpaceModel→ℝ)
    (f₁ : DifferentiableAt ℝ b₁ 0) (f₂ : DifferentiableAt ℝ b₂ 0)
    (read : ∀ᶠ a : ℝ×SpaceModel in 𝓝 0,
      let e := extChartAt STModel p
      let x := e.symm (e p+L a)
      (x∈H.HplusClosed↔a.1=b₁ a.2) ∧ (x∈H.HminusClosed↔a.1=b₂ a.2))
    (l₁ : ∀ u,(fderiv ℝ b₁ 0) (J (u,dz u))=dt u)
    (l₂ : ∀ u,(fderiv ℝ b₂ 0) (J (u,dz u))=dt u)
    (gap : (fderiv ℝ b₁ 0) (J (0,1))≠(fderiv ℝ b₂ 0) (J (0,1)))
    (n : SpaceTimeModel)
    (orthogonal : ∀ u,chartB (coordTensor H.g p) (extChartAt STModel p p)
      n (L (dt u,J (u,dz u)))=0) :
    -(chartB (coordTensor H.g p) (extChartAt STModel p p)
      n (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) (extChartAt STModel p) p (H.T p)))=0 := by
  let Z := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) (extChartAt STModel p) p (H.T p)
  have Hk := rest_mass_actual_original_T_in_both_corner_conormal_kernels H p hp hm L b₁ b₂ f₁ f₂ read
  obtain ⟨u,e⟩ := original_corner_common_physical_kernel_is_lip_tangent L J
    (fderiv ℝ b₁ 0) (fderiv ℝ b₂ 0) dz dt l₁ l₂ gap Z Hk.1 Hk.2
  change -(chartB (coordTensor H.g p) (extChartAt STModel p p) n Z)=0
  rw [←e,orthogonal,neg_zero]

#print axioms rest_mass_actual_past_chrono_frontier_preserved
#print axioms rest_mass_actual_original_T_in_both_corner_conormal_kernels
#print axioms rest_mass_actual_compact_corner_original_lapse_zero
end
end EMClassification.Tod3.RestHarmonic
