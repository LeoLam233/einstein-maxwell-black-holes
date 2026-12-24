import integration_tod3.RestActualOriginalTailActualInverseGerm
import integration_tod3.RestActualOriginalHarmonicOrbitLabel
import DOC_ACTUAL_OPEN_TAIL_TUBE_R2
import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT

/-! A raw-orbit reader on any actual original smooth section, obtained
from the true tail product rather than choosing a separate chart. Its
germ, including the original flow time, is C∞ past the true floor. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def restMassActualRawNativeTailRead (H : ClassificationInput (M:=M) (S:=S))
    (e : (ℝ × H.FarLabel) ≃ₜ H.actualOpenTailTube) (p : H.outside) : SpaceTimeModel := by
  classical
  exact if hp : p∈H.actualOpenTailTube then
    let a := e.symm ⟨p,hp⟩
    normOriginalTailFrame (a.1,a.2.val)
  else 0

theorem rest_mass_actual_raw_native_tail_reader_continuous
    (H : ClassificationInput (M:=M) (S:=S)) (e : (ℝ × H.FarLabel) ≃ₜ H.actualOpenTailTube)
    (p : H.outside) (hp : p∈H.actualOpenTailTube) :
    ContinuousAt (restMassActualRawNativeTailRead H e) p := by
  apply ContinuousOn.continuousAt _ (H.actualOpenTailTube_isOpen.mem_nhds hp)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have C : Continuous (fun q : H.actualOpenTailTube =>
      normOriginalTailFrame ((e.symm q).1,(e.symm q).2.val)) :=
    normOriginalTailFrame.continuous.comp (e.symm.continuous.fst.prodMk
      (continuous_subtype_val.comp e.symm.continuous.snd))
  apply C.congr
  intro q
  change normOriginalTailFrame ((e.symm q).1,(e.symm q).2.val)=restMassActualRawNativeTailRead H e q.val
  unfold restMassActualRawNativeTailRead
  rw [dite_eq_left q.property]

theorem rest_mass_actual_raw_tail_reader_inverts_actual_stationary_flow
    (H : ClassificationInput (M:=M) (S:=S)) (e : (ℝ × H.FarLabel) ≃ₜ H.actualOpenTailTube)
    (eRead : ∀ a,(e a).val.val=H.flow.eval a.1 (H.selectedEnd.ι a.2.val))
    (p : H.outside) (hp : p∈H.actualOpenTailTube) :
    let z := restMassActualRawNativeTailRead H e p
    H.normTailPhysicalPoint z=p.val ∧ H.R<‖(normOriginalTailFrame.symm z).2‖ ∧
      H.actualOrbitProjection p=H.actualTailQuotient (e.symm ⟨p,hp⟩).2 := by
  intro z
  let a := e.symm ⟨p,hp⟩
  have E : z=normOriginalTailFrame (a.1,a.2.val) := dite_eq_left hp
  rw [E]
  have hA : H.tailSweep (a.1,a.2.val)=p.val := by
    have R := eRead a
    have I : e a=⟨p,hp⟩ := e.apply_symm_apply _
    exact R.symm.trans (congrArg (fun q : H.actualOpenTailTube=>q.val.val) I)
  refine ⟨?_,?_,?_⟩
  · change H.tailSweep (normOriginalTailFrame.symm (normOriginalTailFrame (a.1,a.2.val)))=p.val
    rw [normOriginalTailFrame.symm_apply_apply,hA]
  · rw [normOriginalTailFrame.symm_apply_apply]
    exact a.2.property
  · have hE : H.tailSweep (a.1,a.2.val)∈H.outside := by rw [hA];exact p.property
    have W := rest_mass_actual_one_stationary_tail_orbit_reads_original_label H a.1 a.2 hE
    exact (congrArg H.actualOrbitProjection (Subtype.ext hA.symm)).trans W

theorem rest_mass_actual_raw_tail_read_smooth_on_true_section
    (H : ClassificationInput (M:=M) (S:=S)) (e : (ℝ × H.FarLabel) ≃ₜ H.actualOpenTailTube)
    (eRead : ∀ a,(e a).val.val=H.flow.eval a.1 (H.selectedEnd.ι a.2.val))
    (s : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (q : OrbitSpace H.flow H.outside) (hq : s q∈H.actualOpenTailTube)
    (hf : H.TailFloor (normOriginalTailFrame.symm (restMassActualRawNativeTailRead H e (s q))).2) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffAt CutModel STModel ∞ s q →
    ContMDiffAt CutModel 𝓘(ℝ,SpaceTimeModel) ∞ (restMassActualRawNativeTailRead H e ∘ s) q := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro hs
  let d := extChartAt CutModel q
  let p := (s q).val
  let P := (Subtype.val : H.actualOutsideOpen→M) ∘ s
  let Z := restMassActualRawNativeTailRead H e ∘ s
  let r := Z ∘ d.symm
  have hD (y : OrbitSpace H.flow H.outside) (hy : s y∈H.actualOpenTailTube) :=
    rest_mass_actual_raw_tail_reader_inverts_actual_stationary_flow H e eRead (s y) hy
  have Q0 : d.symm (d q)=q := d.left_inv (mem_extChartAt_source q)
  have dC : ContinuousAt d.symm (d q) :=
    (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q).continuousOn.continuousAt
      ((isOpen_extChartAt_target q).mem_nhds (d.map_source (mem_extChartAt_source q)))
  have Zc : ContinuousAt Z q :=
    (rest_mass_actual_raw_native_tail_reader_continuous H e (s q) hq).comp hs.continuousAt
  have rc : ContinuousAt r (d q) := by
    unfold r
    apply ContinuousAt.comp _ dC
    rwa [Q0]
  have PC : ContMDiffAt CutModel STModel ∞ P q :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp q hs
  have rangeCut : range CutModel=(univ : Set SpaceModel) := by simp [CutModel]
  have Pw : ContDiffAt ℝ ∞ (extChartAt STModel p ∘ (P ∘ d.symm)) (d q) := by
    have h := (contMDiffAt_iff.mp PC).2
    rwa [rangeCut,contDiffWithinAt_univ] at h
  have peq : H.normTailPhysicalPoint ∘ r=ᶠ[𝓝 (d q)] (P ∘ d.symm) := by
    have sj : ContinuousAt (s ∘ d.symm) (d q) := by
      apply ContinuousAt.comp _ dC
      rw [Q0]
      exact hs.continuousAt
    have nb := sj.eventually ((H.actualOpenTailTube_isOpen).eventually_mem (show s (d.symm (d q))∈
      H.actualOpenTailTube by rwa [Q0]))
    exact nb.mono (fun y hy=>(hD (d.symm y) hy).1)
  have zr : r (d q)=Z q := congrArg Z Q0
  have rr : H.R<‖(normOriginalTailFrame.symm (r (d q))).2‖ := by
    rw [zr]
    exact (hD q hq).2.1
  have f : H.TailFloor (normOriginalTailFrame.symm (r (d q))).2 := zr ▸ hf
  have src : H.normTailPhysicalPoint (r (d q))∈(extChartAt STModel p).source := by
    rw [zr]
    change H.normTailPhysicalPoint (restMassActualRawNativeTailRead H e (s q))∈(extChartAt STModel p).source
    rw [(hD q hq).1]
    exact mem_extChartAt_source p
  have Rsm := rest_mass_actual_original_raw_tail_read_smooth_in_same_physical_chart H p r (P ∘ d.symm)
    (d q) rr f src rc Pw peq
  apply contMDiffAt_iff.mpr
  refine ⟨Zc,?_⟩
  rw [rangeCut,contDiffWithinAt_univ]
  change ContDiffAt ℝ ∞ r (d q)
  exact Rsm

#print axioms rest_mass_actual_raw_native_tail_reader_continuous
#print axioms rest_mass_actual_raw_tail_reader_inverts_actual_stationary_flow
#print axioms rest_mass_actual_raw_tail_read_smooth_on_true_section
end
end EMClassification.Tod3.RestHarmonic
