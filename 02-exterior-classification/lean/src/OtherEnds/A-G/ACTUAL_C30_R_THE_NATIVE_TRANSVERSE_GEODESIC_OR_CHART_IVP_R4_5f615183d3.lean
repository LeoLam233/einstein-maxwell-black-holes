import TOD6_OTHER_END_ACTUAL_C30R_ONE_GENUINE_ZERO_SECTION_OF_THE_NATIVE_TRANSVERSE_EXPONENTIAL_OWNS_A_UNIFORM_SIGNED_RADIUS_WITH_ITS_ORIGINAL_AFFINE_GEODESIC_AND_BOTH_ACTUAL_RELATIVE_TWO_JETS_FOR_EVERY_LOCAL_LABEL_R4
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_ACTUAL_EINSTEIN_LORENTZ_METRIC_IN_A_TRUE_AFFINE_NULL_EXPONENTIAL_STRIP_HAS_ITS_EXACT_GAUSSIAN_NULL_RADIAL_ROW_ON_THE_ENTIRE_ORIGINAL_OPEN_STRIP_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_NULL_EXPONENTIAL_COLLAR_OF_ANY_SMOOTH_CLOCK_SHEET_HAS_THE_EXACT_WRITTEN_JACOBIAN_BASE_DIFFERENTIAL_PLUS_OUTWARD_RADIAL_COLUMN_AT_EVERY_ZERO_RADIUS_POINT_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_PAYS_AFFINE_SLOT_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_transverse_exponential_of_the_original_single_sheet_pays_the_same_physical_Gaussian_null_radial_row_on_one_uniform_strictly_positive_gauge_radius_directly_from_its_zero_section
    (H:ClassificationInput (M:=M) (S:=S)) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b:E→M)(N:(y:E)→TVec (b y))(O:Set E)(Oo:IsOpen O)(x:E)(hx:x∈O)(c:M)
    (hsrc:∀y∈O,b y∈(extChartAt STModel c).source)(bc:ContinuousOn b O)
    (bs:∀y∈O,ContDiffAt ℝ ∞ (fun k:E=>extChartAt STModel c (b k)) y)
    (ns:∀y∈O,ContDiffAt ℝ ∞ (fun k:E=>chartForward c (b k) (N k)) y)
    (null:∀y∈O,H.g (b y) (N y) (N y)=0):
    let e:=extChartAt STModel c;let S:=fun z:ℝ×E=>H.actualExpBase (b z.2,z.1 • N z.2)
    let W:ℝ×E:=(1,0);let j:=e∘S;let G:=coordTensor H.g c
    ∃d:ℝ,0<d ∧ ∃V:Set E,IsOpen V ∧ x∈V ∧ V⊆O ∧ ∀z∈Ioo (-d) d ×ˢ V,
      S z∈e.source ∧ immersionMetric G j z W W=0 ∧ ∀w:ℝ×E,
        immersionMetric G j z w W=H.g (b z.2)
          (chartBackward c (b z.2) (fderiv ℝ (fun y:E=>e (b y)) z.2 w.2)) (N z.2):=by
  intro e S W j G
  obtain ⟨d,dp,V,Vo,xV,VO,reg,ray⟩:=H.every_actual_zero_section_of_its_original_transverse_exponential_pays_one_uniform_signed_affine_strip_with_the_same_radial_curves_at_all_nearby_labels
    b N O Oo x hx c hsrc bc (fun y h=>(bs y h).of_le (by simp)) (fun y h=>(ns y h).of_le (by simp))
  let I:=Ioo (-d) d
  have jet(z:ℝ×E)(hz:z∈I×ˢV):j z∈e.target ∧ ContDiffAt ℝ (1+1) j z ∧ immersionA G j z W=0:=by
    have zr:=reg z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
    refine ⟨e.map_source zr.1,zr.2,?_⟩
    obtain ⟨q,gq,lq,_⟩:=ray z.2 hz.2
    let U:=(fun a:ℝ=>z.1+a) ⁻¹' I
    have Uo:IsOpen U:=isOpen_Ioo.preimage (continuous_const.add continuous_id)
    have zU:(0:ℝ)∈U:=by simpa only [U,mem_preimage,add_zero] using hz.1
    let g:=fun a:ℝ=>q (z.1+a)
    have arc:TrueGeodesicArc G e.target g U:=by
      intro a ha
      obtain ⟨target,eq⟩:=gq (z.1+a) (Ioo_subset_Icc_self ha)
      have d:HasDerivAt (fun u:ℝ=>z.1+u) 1 a:=(hasDerivAt_id' a).const_add z.1
      refine ⟨target,?_⟩
      change HasDerivAt (q ∘ fun r:ℝ=>z.1+r) (geodesicField (coordTensor H.g c) (q (z.1+a))) a
      exact (eq.scomp a d).congr_deriv (one_smul ℝ _)
    have move(a:ℝ):z+a • W=(z.1+a,z.2):=by
      apply Prod.ext <;> simp [W,smul_eq_mul]
    apply horizon_actual_tube_radial_geodesic_pays_immersion_affine_slot G j z W g U Uo zU arc zr.2
    · intro a ha
      change j (z+a • W)=(q (z.1+a)).1
      rw [move];exact lq _ (Ioo_subset_Icc_self (show z.1+a∈I from ha))
    · intro a ha;rw [move]
      exact (reg (z.1+a,z.2) ⟨Ioo_subset_Icc_self (show z.1+a∈I from ha),hz.2⟩).2.differentiableAt (by norm_num)
  have base(y:E)(hy:y∈V)(w:ℝ×E):
      immersionMetric G j (0,y) w W=H.g (b y) (chartBackward c (b y) (fderiv ℝ (fun k:E=>e (b k)) y w.2)) (N y):=by
    have o:=VO hy
    have s:=hsrc y o
    obtain ⟨zero,_,diff⟩:=H.the_genuine_zero_radius_differential_of_the_physical_single_sheet_clock_collar_is_its_actual_sheet_differential_plus_the_same_normalized_outward_null_column
      b N y c s (bc.continuousAt (Oo.mem_nhds o)) (bs y o) (ns y o)
    change chartB G (e (S (0,y))) (fderiv ℝ j (0,y) w) (fderiv ℝ j (0,y) W)=_
    have zv:S (0,y)=b y:=zero
    have D₀(u:ℝ×E):fderiv ℝ j (0,y) u=fderiv ℝ (fun k:E=>e (b k)) y u.2+u.1 • chartForward c (b y) (N y):=diff u
    rw [zv,D₀ w,D₀ W];simp only [W,map_zero,one_smul,zero_add]
    rw [chartB_read_at_source H.g c (b y) s,map_add,map_smul,chartBackward_forward c (b y) s,
      map_add,add_apply,map_smul,smul_apply,smul_eq_mul,null y o,mul_zero,add_zero]
  have znull(y:E)(hy:y∈V):immersionMetric G j (0,y) W W=0:=by
    rw [base y hy W];simp only [W,map_zero,zero_apply]
  have rows:=H.on_an_actual_affine_null_clock_strip_the_whole_original_gaussian_null_radial_row_is_constant_in_physical_affine_radius_by_the_diagonal_Koszul_identity
    c j d dp V Vo jet znull
  exact ⟨d,dp,V,Vo,xV,VO,fun z hz=>⟨(reg z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).1,(rows z hz).1,
    fun w=>((rows z hz).2 w).trans (base z.2 hz.2 w)⟩⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_transverse_exponential_of_the_original_single_sheet_pays_the_same_physical_Gaussian_null_radial_row_on_one_uniform_strictly_positive_gauge_radius_directly_from_its_zero_section
