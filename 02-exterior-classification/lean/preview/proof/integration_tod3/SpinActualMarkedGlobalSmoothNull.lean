import integration_tod3.SpinActualMarkedGlobalRepresentative

/-! The genuine weighted Hilbert annihilator is represented by
one globally smooth, pointwise Dirac-null physical section. Its
actual original weight and measure are retained after gluing. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinWeak
open scoped Topology ContDiff BigOperators Matrix NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_nativeLocalRepresentative_smooth_in_other_chart
    (F : ActualC30RMarkedSpinLift A) {u t : ∀ x,F.PhysicalFiber x}
    {p q : M} (R : F.NativeLocalRepresentative u p)
    (trans : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (same : ∀ y∈R.domain,F.writtenSection t p y=R.z y) :
    ∀ a,ContDiffOn ℝ ∞ (fun w=>F.writtenSection t q w a)
      ((A.chart q).target∩(A.chart q).symm ⁻¹' R.nativeRegion) := by
  let P := A.chart p
  let Q := A.chart q
  let W := Q.target∩Q.symm ⁻¹' R.nativeRegion
  let T := A.transition q p
  let L := fun w=>F.lift p q (Q.symm w)
  have pS (w : SpaceModel) (hw : w∈W) : Q.symm w∈P.source := (R.physical_to_written hw.2).1
  have inO : W⊆(A.spinOverlap q p : Set SpaceModel) :=
    fun w hw=>⟨hw.1,pS w hw⟩
  have D : MapsTo T W R.domain := fun _ hw=>(R.physical_to_written hw.2).2
  have O : MapsTo T W (A.spinOverlap p q : Set SpaceModel) := by
    intro w hw
    refine ⟨P.map_source (pS w hw),?_⟩
    change P.symm (P (Q.symm w))∈Q.source
    rw [P.left_inv (pS w hw)]
    exact Q.map_target hw.1
  have Ct := (trans q p).mono inO
  have Cs : ContDiffOn ℝ ∞ (fun w=>(L w).1) W :=
    ((F.smoothScalar p q).comp Ct O).congr (fun w hw=>by
      change (F.lift p q (Q.symm w)).1=(F.lift p q (P.symm (P (Q.symm w)))).1
      rw [P.left_inv (pS w hw)])
  have Cv (b : Ix3) : ContDiffOn ℝ ∞ (fun w=>(L w).2 b) W :=
    ((F.smoothVector p q b).comp Ct O).congr (fun w hw=>by
      change (F.lift p q (Q.symm w)).2 b=(F.lift p q (P.symm (P (Q.symm w)))).2 b
      rw [P.left_inv (pS w hw)])
  have Cu (b : Fin 2) : ContDiffOn ℝ ∞ (fun w=>R.z (T w) b) W := (R.smooth b).comp Ct D
  intro a
  exact (actual_native_spin_quaternion_action_is_smooth L (R.z ∘ T) Cs Cv Cu a).congr
    (fun w hw=>by
      have S := F.writtenSection_reads_same_physical_overlap t (O hw)
      change F.writtenSection t q (Q (P.symm (P (Q.symm w))))=
        nativeSpinQAction (F.lift p q (P.symm (P (Q.symm w))))
          (F.writtenSection t p (T w)) at S
      rw [P.left_inv (pS w hw),Q.right_inv hw.1,same (T w) (D hw)] at S
      exact congrFun S a)

theorem actual_glued_representative_smooth_and_Dirac_zero
    (F : ActualC30RMarkedSpinLift A) {u t : ∀ x,F.PhysicalFiber x}
    (R : ∀ p,F.NativeLocalRepresentative u p)
    (trans : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (same : ∀ p y,y∈(R p).domain→F.writtenSection t p y=(R p).z y) :
    F.SmoothSection t ∧ F.physicalDirac t=F.realZero := by
  constructor
  · intro q a y hy
    let Q := A.chart q
    let x := Q.symm y
    let W := Q.target∩Q.symm ⁻¹' (R x).nativeRegion
    have Wo : IsOpen W :=
      Q.symm.continuousOn.isOpen_inter_preimage Q.open_target (R x).nativeRegion_open
    have yW : y∈W := ⟨hy,(R x).original_center_in_nativeRegion⟩
    have C := F.actual_nativeLocalRepresentative_smooth_in_other_chart (q:=q) (R x) trans (same x) a
    exact ((C y yW).contDiffAt (Wo.mem_nhds yW)).contDiffWithinAt
  · funext x
    let y := A.chart x x
    have near : F.writtenSection t x=ᶠ[𝓝 y](R x).z :=
      ((R x).openDomain.eventually_mem (R x).center).mono (same x)
    have Z := (F.actual_marked_chartDirac_function_germ x near).trans ((R x).diracZero y (R x).center)
    let c : WrittenChart A x := ⟨x,A.memSource x⟩
    change F.write c (F.chartDirac x (F.writtenSection t x) y)=F.realZero x
    rw [Z]
    apply (F.chartEquiv c).injective
    change F.read c (F.write c 0)=F.read c (F.realZero x)
    rw [F.read_write_in_own_chart,F.read_realZero]

end ActualC30RMarkedSpinLift

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M] [Nonempty M]
  {A : ActualSpatialMetricAtlas M}

namespace ActualSpinBorelPartition

theorem actual_weighted_Dirac_annihilator_is_same_global_smooth_null
    (B : ActualSpinBorelPartition A) (F : ActualC30RMarkedSpinLift A)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (weight : M→ℝ≥0) (wc : Continuous weight) (wp : ∀ x,0<weight x)
    (g : SpinWeightedL2 ActualSpinHilbert A.volume (fun x=>(weight x)⁻¹))
    (ann : g∈(B.actualWeightedDiracRange F smooth weight wc wp)ᗮ)
    (mark : M→SpaceModel→ℝ)
    (mark1 : ∀ p y,y∈(A.chart p).target→mark p y*mark p y=1)
    (markLocal : ∀ p y,y∈(A.chart p).target→mark p=ᶠ[𝓝 y](fun _=>mark p y))
    (frame : ∀ p y,y∈(A.chart p).target→
      F.coframe p y=actualPhysicalOrientedSpinCoframe (mark p y) (A.metric p y))
    (sym : ∀ p y,y∈(A.chart p).target→∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) :
    ∃ t : ∀ x,F.PhysicalFiber x,
      F.SmoothSection t ∧ F.physicalDirac t=F.realZero ∧
      B.readHilbert F t=ᵐ[A.volume] spinWeightedDualRead A.volume weight g ∧
      MemLp (B.readHilbert F t) 2 (SpinWeightedMeasure A.volume weight) := by
  let v := spinWeightedDualRead A.volume weight g
  let u := B.writeHilbert F v
  have localRep (p : M) : Nonempty (F.NativeLocalRepresentative u p) := by
    obtain ⟨V,q,O,C,S,D,E,Z⟩ :=
      B.actual_weighted_Dirac_range_annihilator_locally_smooth_and_null F smooth weight wc wp g ann
        mark mark1 markLocal frame sym pos p ((A.chart p).map_source (A.memSource p))
    exact ⟨⟨V,O,C,S,q,D,E,Z⟩⟩
  let R := fun p=>Classical.choice (localRep p)
  obtain ⟨t,T,ae⟩ := F.actual_nativeLocalRepresentatives_agree_in_physical_bundle u R
  obtain ⟨C,Z⟩ := F.actual_glued_representative_smooth_and_Dirac_zero R smooth T
  have ae' : B.readHilbert F t=ᵐ[A.volume] v := by
    filter_upwards [ae] with x h
    have readback := B.chosen_read_write_inverse F v
    unfold u at h
    change actualSpinHilbertOf (F.read (B.chosenChart x) (t x))=v x
    rw [h]
    exact congrFun readback x
  have E := (withDensity_absolutelyContinuous A.volume (fun x=>(weight x:ℝ≥0∞))).ae_le ae'
  have P := actual_spinWeightedDualRead_memLp A.volume weight wc.measurable wp g
  refine ⟨t,C,Z,ae',?_⟩
  exact (memLp_congr_ae E).mpr P

#print axioms actual_weighted_Dirac_annihilator_is_same_global_smooth_null
end ActualSpinBorelPartition
end
end EMClassification.Tod3.SpinClifford
