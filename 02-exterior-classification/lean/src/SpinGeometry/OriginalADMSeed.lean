import C30RSeatSpin.ErnstOuterSmooth
import C30RSeatSpin.PositiveEndAmplitude
import integration_tod3.RestActualOriginalReceiptMassUnits
import integration_tod3.SpinActualTheSingleOriginalPolarEndSuppliesAllTrueRaysTheirCommonGreenGrowthAndTheExactRadialElectricAnnulus

/-! Actual positively extended ADM spin amplitude on the unchanged exterior
and its labelled native chart. The positivity is obtained from the mass
coefficient of the very same Einstein–Maxwell input; there is no globally
positive lapse, spin atlas, spinor, or local Dirac solution premise. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
variable {P S:Type*} [TopologicalSpace P] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel P] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ P] [IsManifold CutModel ∞ S]

theorem original_nonzero_positive_ernst_tail (H:ClassificationInput (M:=P) (S:=S)) (τ:ℝ)
    (O:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<O.sameADMMass) :
    ∃R:ℝ,O.productRadius<R ∧ ∀y:SpaceModel,R≤‖y‖→
      0<trueOuterErnstLapse H τ O y ∧ ContDiffAt ℝ ∞ (trueOuterErnstLapse H τ O) y := by
  classical
  let C:=O.A.toPhysicalChart
  let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
  let w:=restTimeWrittenSlice τ
  let Er:=fun y=>C.ernst ψ (w y)
  let u:=fun y=>(1-Er y)/2
  let s:=max O.cutRadius 0 + 1
  have sc:O.cutRadius<s:=(le_max_left _ _).trans_lt (lt_add_one _)
  have sp:0<s:=(le_max_right _ _).trans_lt (lt_add_one _)
  have mo:(-2*(O.sameADMMass:ℂ))≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr mp.ne')
  have spheres (z:ℝ→SpaceModel) (rad:∀ᶠr in atTop,‖z r‖=r) :
      ∀ᶠr in atTop,u (z r)≠0 := by
    have ee := (rest_mass_actual_receipt_true_mass_and_both_charges_monopoles H τ O s sc sp z rad).1
    filter_upwards [ee.eventually_ne mo] with r nonzero
    intro uz
    change (1-Er (z r))/2=0 at uz
    have val : (1:ℂ)=Er (z r) := sub_eq_zero.mp ((div_eq_zero_iff.mp uz).resolve_right (by norm_num))
    apply nonzero
    change (r:ℂ)*(Er (z r)-1)=0
    rw [←val,sub_self,mul_zero]
  obtain ⟨R0,uniform⟩ := actual_outer_uniform_exterior_from_all_true_moving_spheres
    (fun y=>u y≠0) spheres (endUnitAxis 0) (Recovery.actual_recovery_end_axis_norm 0)
  let R:=max R0 O.productRadius+1
  have RR:O.productRadius<R := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨R,RR,fun y hy=>?_⟩
  have late: R0≤‖y‖:= ((le_max_left _ _).trans (le_of_lt (lt_add_one _))).trans hy
  have far := RR.trans_le hy
  have physical:=C.timelike (w y) (O.simultaneousCut y far).1
  have uPos:0<Complex.normSq (u y) := Complex.normSq_pos.mpr (uniform y late)
  have p:0<trueOuterErnstLapse H τ O y := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr physical) uPos)
  exact ⟨p,original_positive_lapse_smooth H τ O y far p⟩

variable {Y I:Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y]

/-- Only the actual labelled end and its marked ADM chart are used to move
the literal source expression to the physical half. The positive extension
is a conclusion; on all deeper original end points it has the same germ as
the physical mass-dependent expression, hence the same derivative of every
order. -/
theorem original_adm_positive_seed_amplitude
    (H:ClassificationInput (M:=P) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass) (D:ActualSpinEndHeightCover Y I)
    (A:ActualSpatialMetricAtlas Y) (i:I) (p:Y)
    (tail:D.tail i⊆(A.chart p).source)
    (chart:ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (b:ℝ) (rad:∀x∈D.tail i,b<D.depth i x→‖A.chart p x‖=Real.exp (D.depth i x)) :
    ∃(L:Y→ℝ)(R:ℝ),b<R ∧ 2<R ∧
      ContMDiff CutModel RModel ∞ L ∧ (∀x,0<L x) ∧
      (∀x∈D.tail i,R<D.depth i x → L=ᶠ[𝓝 x](trueOuterErnstLapse H τ O ∘ A.chart p)) ∧
      (∀x∉D.tail i,L=ᶠ[𝓝 x](fun _=>1)) := by
  obtain ⟨r0,_,phys⟩:=original_nonzero_positive_ernst_tail H τ O mp
  let B:=max r0 b
  have native (x:Y) (hx:x∈D.tail i) (d:B<D.depth i x) :
      0<(trueOuterErnstLapse H τ O ∘ A.chart p) x ∧
      ContMDiffAt CutModel RModel ∞ (trueOuterErnstLapse H τ O ∘ A.chart p) x := by
    have bLt:b<D.depth i x := (le_max_right _ _).trans_lt d
    have grow : r0≤‖A.chart p x‖ := by
      rw [rad x hx bLt]
      have rd : r0<D.depth i x := (le_max_left _ _).trans_lt d
      linarith only [rd,Real.add_one_le_exp (D.depth i x)]
    obtain ⟨pos,sm⟩:=phys (A.chart p x) grow
    refine ⟨pos,?_⟩
    exact sm.contMDiffAt.comp x ((chart x (tail hx)).contMDiffAt ((A.chart p).open_source.mem_nhds (tail hx)))
  obtain ⟨L,R,BR,two,C,pos,same,off⟩ :=
    extend_actual_positive_end_germ D i B (trueOuterErnstLapse H τ O ∘ A.chart p) native
  exact ⟨L,R,(le_max_right _ _).trans_lt BR,two,C,pos,same,off⟩

#print axioms original_nonzero_positive_ernst_tail
#print axioms original_adm_positive_seed_amplitude
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin