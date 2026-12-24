import C30RTod5TheSameMeasuredAngularMetricPaysItsActualWrittenDensityAndFullOpenSupportOnItsOwnCarrierR4
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Around each original angular point, the genuinely measured scalar
has an L² Lebesgue representative in the very same physical coordinates.
The identity for arbitrary coordinate tests includes exactly the written
area density, and uses no chosen change of measure or second atlas. -/
theorem c30rTod5_the_same_angular_L2_density_and_its_measured_tests_read_in_their_actual_original_coordinate_room
    (A : ActualOriginalAngleMetricAtlas Y) (μ : Measure Y)
    (read : ∀ i,μ.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source)
    (p : Y) (positive : ∀ z∈(A.chart p).target,0<A.realDensity p z)
    (u : Y→ℝ) (uM : Measurable u) (u2 : MemLp u 2 μ) :
    let e := A.chart p
    ∃ W : Set LabelPlane,IsOpen W ∧ e p∈W ∧ W⊆e.target ∧
      MemLp (u∘e.symm) 2 ((volume : Measure LabelPlane).restrict W) ∧
      ∀ F : LabelPlane→ℝ,Measurable F→
        (∫ x in e.source∩e ⁻¹' W,u x*F (e x) ∂μ)=
          ∫ z in W,A.realDensity p z*(u (e.symm z)*F z) := by
  classical
  intro e
  let d : LabelPlane→ℝ := A.realDensity p
  let w : LabelPlane→ℝ≥0∞ := fun z=>ENNReal.ofReal (d z)
  let k := d (e p)/2
  have ep : e p∈e.target := e.map_source (A.centered p)
  have kP : 0<k := half_pos (positive _ ep)
  let W : Set LabelPlane := e.target∩d ⁻¹' Ioi k
  have Wo : IsOpen W :=
    (A.densityContinuous p).isOpen_inter_preimage e.open_target isOpen_Ioi
  have Win : e p∈W := ⟨ep,half_lt_self (positive _ ep)⟩
  have Wt : W⊆e.target := inter_subset_left
  let ν : Measure LabelPlane := (volume : Measure LabelPlane).restrict W
  let f : Y→LabelPlane := nullAreaChartExtension e.symm (e p)
  let b : LabelPlane→Y := nullAreaChartExtension e p
  have fm : Measurable f := nullAreaChartExtension_measurable e.symm (e p)
  have bm : Measurable b := nullAreaChartExtension_measurable e p
  have fS {x : Y} (X : x∈e.source) : f x=e x := by
    change nullAreaChartExtension e.symm (e p) x=e x
    unfold nullAreaChartExtension
    exact piecewise_eq_of_mem e.source (fun z=>e z) (fun _=>e p) X
  have bS {z : LabelPlane} (Z : z∈e.target) : b z=e.symm z := by
    change nullAreaChartExtension e p z=e.symm z
    unfold nullAreaChartExtension
    exact piecewise_eq_of_mem e.target (fun z=>e.symm z) (fun _=>p) Z
  let σ : Measure Y := μ.restrict (e.source∩e ⁻¹' W)
  have source : e.source∩e ⁻¹' W=e.source∩f ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨X,Z⟩
      exact ⟨X,by simpa only [mem_preimage,fS X] using Z⟩
    · rintro ⟨X,Z⟩
      exact ⟨X,by simpa only [mem_preimage,fS X] using Z⟩
  have subm : σ≤μ := Measure.restrict_le_self
  have R : σ=(μ.restrict e.source).restrict (f ⁻¹' W) := by
    unfold σ
    rw [source,Measure.restrict_restrict (Wo.measurableSet.preimage fm),inter_comm]
  have fR : Measure.map f σ=ν.withDensity w := by
    have M : Measure.map f σ=(Measure.map f (μ.restrict e.source)).restrict W := by
      ext T Tm
      rw [R,Measure.map_apply fm Tm,Measure.restrict_apply (Tm.preimage fm),
        Measure.restrict_apply Tm,Measure.map_apply fm (Tm.inter Wo.measurableSet)] <;> rfl
    rw [M]
    have P : Measure.map f (μ.restrict e.source)=
        (((volume : Measure LabelPlane).withDensity w).restrict e.target) :=
      c30rTod5_the_original_angular_metric_measure_has_its_literal_local_written_density A μ read p
    rw [P,Measure.restrict_restrict Wo.measurableSet,inter_eq_left.mpr Wt,restrict_withDensity Wo.measurableSet]
  have Xm : MeasurableSet (e.source∩e ⁻¹' W) := by
    rw [source]
    exact e.open_source.measurableSet.inter (Wo.measurableSet.preimage fm)
  have onRoom : ∀ᵐ x∂σ,x∈e.source∩e ⁻¹' W := ae_restrict_mem Xm
  have bR : Measure.map b (ν.withDensity w)=σ := by
    rw [←fR,Measure.map_map bm fm]
    have eq : b∘f=ᵐ[σ] id := by
      filter_upwards [onRoom] with x X
      change b (f x)=x
      rw [fS X.1,bS (e.map_source X.1),e.left_inv X.1]
    rw [Measure.map_congr eq,Measure.map_id]
  have forσ : MemLp u 2 σ := u2.mono_measure subm
  have written : MemLp (u∘b) 2 (ν.withDensity w) := by
    rw [← bR] at forσ
    exact forσ.comp_of_map bm.aemeasurable
  have dom : ENNReal.ofReal k • ν≤ν.withDensity w := by
    rw [←withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem Wo.measurableSet] with z Z
    exact ENNReal.ofReal_le_ofReal (show k≤d z from Z.2.le)
  have ko : ENNReal.ofReal k≠0 := (ENNReal.ofReal_pos.mpr kP).ne'
  have kt : ENNReal.ofReal k≠∞ := ENNReal.ofReal_ne_top
  have invdom : ν≤(ENNReal.ofReal k)⁻¹ • ν.withDensity w := by
    have c : (ENNReal.ofReal k)⁻¹ • (ENNReal.ofReal k • ν)≤
        (ENNReal.ofReal k)⁻¹ • (ν.withDensity w) := smul_le_smul_left (ENNReal.ofReal k)⁻¹ dom
    rwa [smul_smul,ENNReal.inv_mul_cancel ko kt,one_smul] at c
  have lu : MemLp (u∘b) 2 ν :=
    written.of_measure_le_smul (ENNReal.inv_ne_top.mpr ko) invdom
  have nativeEq : u∘b=ᵐ[ν] u∘e.symm := by
    filter_upwards [ae_restrict_mem Wo.measurableSet] with z Z
    change u (b z)=u (e.symm z)
    rw [bS (Wt Z)]
  refine ⟨W,Wo,Win,Wt,(memLp_congr_ae nativeEq).mp lu,?_⟩
  intro F FM
  let Ξ : LabelPlane→ℝ := fun z=>u (b z)*F z
  have MS : Measurable Ξ := (uM.comp bm).mul FM
  have T : (∫ x,u x*F (e x) ∂σ)=(∫ z,Ξ z ∂ν.withDensity w) := by
    rw [←fR,integral_map fm.aemeasurable MS.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [onRoom] with x X
    dsimp only [Ξ]
    rw [fS X.1,bS (e.map_source X.1),e.left_inv X.1]
  have wM : AEMeasurable w ν :=
    (ENNReal.continuous_ofReal.comp_continuousOn ((A.densityContinuous p).mono Wt)).aemeasurable Wo.measurableSet
  change (∫ x,u x*F (e x) ∂σ)=∫ z,d z*(u (e.symm z)*F z) ∂ν
  rw [T,integral_withDensity_eq_integral_toReal_smul₀ wM (Eventually.of_forall
    (fun y=>(ENNReal.ofReal_lt_top : ENNReal.ofReal (d y)<∞)))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Wo.measurableSet] with z Z
  have nonneg : 0≤d z := (positive z (Wt Z)).le
  simp only [w,Ξ,ENNReal.toReal_ofReal nonneg,bS (Wt Z),smul_eq_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_angular_L2_density_and_its_measured_tests_read_in_their_actual_original_coordinate_room