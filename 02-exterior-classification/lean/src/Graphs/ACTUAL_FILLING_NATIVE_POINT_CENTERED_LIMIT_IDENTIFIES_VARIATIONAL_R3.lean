import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_UNIFORM_APPROX_TRUE_MEAN_NORMALIZE_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PHYSICAL_UNIFORM_TO_SAME_L2_INVERSE_R2

/-! Point normalization of the Hölder height and physical
mean normalization of the L² variational inverse are different.
Uniform limits of the former still identify the latter exactly. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open EMClassification.Tod3.SpinClifford
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]

theorem actualFilling_boundedContinuous_physical_memLp
    (μ : Measure B) [IsFiniteMeasure μ] (u : B→ᵇℝ) :
    MemLp (u:B→ℝ) 2 μ :=
  MemLp.of_bound u.continuous.measurable.aestronglyMeasurable ‖u‖
    (Eventually.of_forall u.norm_coe_le_norm)

theorem actualFilling_moving_physical_centering_preserves_uniform
    (μ : Measure B) [IsFiniteMeasure μ] (pos : 0<μ.real univ)
    (u : ℕ→B→ᵇℝ) (q : B→ᵇℝ)
    (U : TendstoUniformly (fun n x=>u n x) q atTop) :
    TendstoUniformly (fun n=>actualFillingSubtractPhysicalMean μ (u n))
      (actualFillingSubtractPhysicalMean μ q) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε E
  filter_upwards [Metric.tendstoUniformly_iff.mp U (ε/3) (by positivity)] with n hn x
  let v : B→ᵇℝ := u n-q
  have I (f : B→ᵇℝ) : Integrable (f:B→ℝ) μ :=
    (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall f.norm_coe_le_norm)
  have vb : ‖v‖≤ε/3 := (BoundedContinuousFunction.norm_le (by positivity)).2 (fun y=>by
    change ‖u n y-q y‖≤_
    simpa only [Real.norm_eq_abs,Real.dist_eq,abs_sub_comm] using (hn y).le)
  have M := (actualFilling_same_physical_mean_is_sup_contraction μ pos v).trans vb
  have m : (∫ y,v y ∂μ)=(∫ y,u n y ∂μ)-(∫ y,q y ∂μ) :=
    integral_sub (I (u n)) (I q)
  have K : |u n x-q x|≤ε/3 := by
    simpa only [Real.dist_eq,abs_sub_comm] using (hn x).le
  rw [Real.dist_eq,abs_sub_comm]
  change |(u n x-(∫ y,u n y ∂μ)/μ.real univ)-(q x-(∫ y,q y ∂μ)/μ.real univ)|<ε
  rw [show (u n x-(∫ y,u n y ∂μ)/μ.real univ)-(q x-(∫ y,q y ∂μ)/μ.real univ)=
      (u n x-q x)-(∫ y,v y ∂μ)/μ.real univ by rw [m]; ring]
  exact ((abs_sub _ _).trans (add_le_add K M)).trans_lt (by linarith only [E])

theorem actualFilling_subtract_mean_recovers_known_zero_mean_from_point_shift
    (μ : Measure B) [IsFiniteMeasure μ] (pos : 0<μ.real univ)
    (u : B→ᵇℝ) (c : ℝ) (u₀ : (∫ x,u x ∂μ)=0) :
    actualFillingSubtractPhysicalMean μ (fun x=>u x-c)=u := by
  funext x
  have I : Integrable (u:B→ℝ) μ :=
    (integrable_const ‖u‖).mono' u.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall u.norm_coe_le_norm)
  unfold actualFillingSubtractPhysicalMean
  rw [integral_sub I (integrable_const c),u₀,integral_const,smul_eq_mul]
  field_simp [pos.ne']
  ring

theorem actualFilling_uniform_point_centered_limit_reads_same_variational_L2
    (μ : Measure B) [IsFiniteMeasure μ] (pos : 0<μ.real univ)
    (u : ℕ→B→ᵇℝ) (q a : B→ᵇℝ) (c : ℕ→ℝ) (C : ℝ) (C₀ : 0≤C)
    (U : TendstoUniformly (fun n x=>u n x-c n) q atTop)
    (ub : ∀ n x,|u n x|≤C)
    (qB : ∀ x,|actualFillingSubtractPhysicalMean μ q x|≤C)
    (u₀ : ∀ n,(∫ x,u n x ∂μ)=0)
    (aRead : (a:B→ℝ)=actualFillingSubtractPhysicalMean μ q)
    (T : Lp ℝ 2 μ) (G : Tendsto (fun n=>(actualFilling_boundedContinuous_physical_memLp μ (u n)).toLp
      (u n:B→ℝ)) atTop (𝓝 T)) :
    actualFillingSubtractPhysicalMean μ q=ᵐ[μ] (T:B→ℝ) := by
  let Bc (n : ℕ) : B→ᵇℝ := u n-BoundedContinuousFunction.const B (c n)
  have UR : TendstoUniformly (fun n x=>Bc n x) q atTop := U
  have L := actualFilling_moving_physical_centering_preserves_uniform μ pos Bc q UR
  have E (n : ℕ) : actualFillingSubtractPhysicalMean μ (Bc n)=u n :=
    actualFilling_subtract_mean_recovers_known_zero_mean_from_point_shift μ pos (u n) (c n) (u₀ n)
  have LF : TendstoUniformly (fun n x=>u n x) a atTop := by
    have z : (fun n=>actualFillingSubtractPhysicalMean μ (Bc n))=fun n=>(u n:B→ℝ) := funext E
    change TendstoUniformly (fun n=>(u n:B→ℝ)) (a:B→ℝ) atTop
    rw [aRead]
    rwa [z] at L
  have lim := actualFilling_physical_uniform_load_approximants_same_L2 μ (fun n x=>u n x) a
    (fun n=>actualFilling_boundedContinuous_physical_memLp μ (u n))
    (actualFilling_boundedContinuous_physical_memLp μ a) C C₀ ub
    (fun x=>by rw [show a x=actualFillingSubtractPhysicalMean μ q x from congrFun aRead x]; exact qB x) LF
  have E' := tendsto_nhds_unique lim G
  simpa only [E',←aRead] using (MemLp.coeFn_toLp (actualFilling_boundedContinuous_physical_memLp μ a)).symm

theorem actualFilling_same_point_centered_height_unique_of_ae_mean_read
    [Nonempty B] [SecondCountableTopology B]
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (x₀ : B) (u v : B→ᵇℝ) (U : u x₀=0) (V : v x₀=0)
    (eq : actualFillingSubtractPhysicalMean A.volume u=ᵐ[A.volume]
      actualFillingSubtractPhysicalMean A.volume v) :
    u=v := by
  let f := actualFillingSubtractPhysicalMean A.volume u
  let g := actualFillingSubtractPhysicalMean A.volume v
  have fc : Continuous f := u.continuous.sub continuous_const
  have gc : Continuous g := v.continuous.sub continuous_const
  let O := {x : B | f x≠g x}
  have oo : IsOpen O := (isClosed_eq fc gc).isOpen_compl
  have z : A.volume O=0 := ae_iff.mp eq
  have point (x : B) : f x=g x := by
    by_contra h
    exact (actualGraph_physical_atlas_open_positive A O oo ⟨x,h⟩).ne' z
  have centers := point x₀
  change u x₀-(∫ y,u y ∂A.volume)/A.volume.real univ=
    v x₀-(∫ y,v y ∂A.volume)/A.volume.real univ at centers
  rw [U,V,zero_sub,zero_sub,neg_inj] at centers
  ext x
  have X := point x
  change u x-(∫ y,u y ∂A.volume)/A.volume.real univ=
    v x-(∫ y,v y ∂A.volume)/A.volume.real univ at X
  rwa [centers,sub_left_inj] at X

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_moving_physical_centering_preserves_uniform
#print axioms EMClassification.Tod4.actualFilling_uniform_point_centered_limit_reads_same_variational_L2
#print axioms EMClassification.Tod4.actualFilling_same_point_centered_height_unique_of_ae_mean_read
