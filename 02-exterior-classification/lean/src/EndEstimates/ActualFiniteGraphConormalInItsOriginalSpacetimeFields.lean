import C30RTod6UniformOriginalFiniteFluxAtlas
import C30RSeatSpin.OriginalPhysicalTheSameOddFiniteSeamReadsItsTrueAngularTangentAndAllFourOriginalMixedZeroRows
import integration_tod3.SpinActualTheRegularFiniteFaceNativeNormalPaysTheSameThresholdAndItsZeroTraceWithoutDividingByLapseR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford Tod3.Recovery
open Tod3.SpinEnd
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ × ℝ
local notation "D4" => Matrix Ix4 Ix4 ℝ
local notation "Sg" => actualGraphFaceMetricSign
local notation "Rr" => actualFaceReflectLinear

local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


/-- The actual three graph columns are first moved by exactly the same
two positive null rulers as the event. They are not a second chart. -/
def c30rTod6NullGraphEvent (μ ν:ℝ)(w:SpaceModel→ℝ)(x:SpaceModel):SpaceTimeModel:=
 c30rTod6PhysicalNullRelabel μ ν (actualStationaryGraphWrittenInclusion w x)

def c30rTod6NullTangentColumn (μ ν:ℝ)(w:SpaceModel→ℝ)(x:SpaceModel)(j:Ix3):SpaceTimeModel:=
 c30rTod6PhysicalNullRelabel μ ν (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x (endUnitAxis j))

private theorem tod6_graph_cols_smooth {U:Set SpaceModel}(oU:IsOpen U)(μ ν:ℝ)(w:SpaceModel→ℝ)
 (ws:ContDiffOn ℝ ∞ w U):
 ContDiffOn ℝ ∞ (c30rTod6NullGraphEvent μ ν w) U ∧
 ∀j:Ix3,ContDiffOn ℝ ∞ (fun x=>c30rTod6NullTangentColumn μ ν w x j) U:=by
 let L:=c30rTod6PhysicalNullRelabel μ ν
 have gs:ContDiffOn ℝ ∞ (actualStationaryGraphWrittenInclusion w) U:=
   actualAxisRepack.symm.contDiff.comp_contDiffOn (ws.prodMk contDiffOn_id)
 constructor
 · exact L.contDiff.comp_contDiffOn gs
 · intro j x hx
   have d:ContDiffAt ℝ ∞ (fun x=>fderiv ℝ (actualStationaryGraphWrittenInclusion w) x (endUnitAxis j)) x:=
     ((gs.contDiffAt (oU.mem_nhds hx)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
   exact (L.contDiff.contDiffAt.comp x d).contDiffWithinAt

/-- At an odd graph's own seam the two actual tangent columns in the angular
directions are the unchanged null-chart angular unit vectors. -/
theorem c30rTod6_the_two_moving_angular_columns_at_the_real_seam_are_the_original_two_screen_columns
 (μ ν:ℝ)(w:SpaceModel→ℝ)(x:SpaceModel)(xz:x 0=0)
 (odd:∀z,w (actualGraphFaceReflect z)= -w z)(dw:DifferentiableAt ℝ w x):
 c30rTod6NullTangentColumn μ ν w x 1=eAxis 2 ∧ c30rTod6NullTangentColumn μ ν w x 2=eAxis 3:=by
 have one(j:Fin 2):c30rTod6NullTangentColumn μ ν w x j.succ=eAxis j.succ.succ:=by
  have v0:endUnitAxis j.succ 0=0:=by fin_cases j <;> simp [endUnitAxis]
  have td: fderiv ℝ (actualStationaryGraphWrittenInclusion w) x (endUnitAxis j.succ)=
      actualAxisRepack.symm (0,endUnitAxis j.succ):=
    (the_actual_odd_finite_height_has_zero_tangential_derivative_and_its_original_graph_writes_each_seam_tangent_on_the_two_unchanged_angular_axes w x xz odd dw (endUnitAxis j.succ) v0).2
  have ax:actualAxisRepack.symm (0,endUnitAxis j.succ)=eAxis j.succ.succ:=by
    apply actualAxisRepack.injective
    rw [actualAxisRepack.apply_symm_apply]
    apply Prod.ext
    · change (0:ℝ)=(eAxis j.succ.succ) 0
      have hz : (0:Fin 4) ≠ j.succ.succ := (Fin.succ_ne_zero j.succ).symm
      simp [eAxis,hz]
    · apply PiLp.ext
      intro l
      change (endUnitAxis j.succ) l=(eAxis j.succ.succ) l.succ
      simp [endUnitAxis,eAxis,eq_comm]
  change c30rTod6PhysicalNullRelabel μ ν _ = _
  rw [td,ax]
  apply c30rTod6_true_positive_units_fix_angular_zero
  · fin_cases j <;> simp [eAxis]
  · fin_cases j <;> simp [eAxis]
 exact ⟨one 0,one 1⟩

private theorem tod6_all_true_screen_orth (B:E→L[ℝ]E→L[ℝ]ℝ)(n:E)
 (H₂:B n (eAxis 2)=0)(H₃:B n (eAxis 3)=0)(a:E)(a0:a 0=0)(a1:a 1=0):B n a=0:=by
 have split:a=a 2 • eAxis 2+a 3 • eAxis 3:=by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [eAxis,a0,a1]
 calc B n a=B n (a 2 • eAxis 2+a 3 • eAxis 3):=congrArg (B n) split
      _=0:=by simp [map_add,map_smul,H₂,H₃]

def c30rTod6FourNativeRows (g F K:Cov2)(s:ℝ):Fin 4→Cov2:=
 ![F,writtenFixedHodge g F s,K,writtenFixedHodge g K s]

/-- One true physical orientation fixes the sign on the connected positive part
of the original room and supplies all four signed smooth coefficient fields. -/
theorem c30rTod6_the_same_raw_physical_end_determines_the_single_signed_smooth_four_field_record_for_its_genuine_positive_quadrant
 (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)(X:E→M)(g F:Cov2)(v:E→E)
 (O:Opens E)(p:E)(po:p∈O)(p0:p 0=0)(p1:p 1=0)(nd:∀z∈O,(g z).det<0)
 (gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
 (fs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>F z i j) O)(vs:ContDiffOn ℝ ∞ v O)
 (real:∀z∈O,0<z 0→0<z 1→ ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside ∧
  g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull X H.F z ∧
  mfderiv STModel STModel X z (v z)=H.T (X z) ∧
  writtenKillingTwo g v z=restMassActualNativeSpacetimeTensorPull X (actualExteriorOne (fun q=>H.g q (H.T q))) z):
 let K₂:=actualExteriorOne (fun q=>H.g q (H.T q))
 let B:Fin 4→MetricField M:=![H.F,actualOrientedDual o H.g H.F,K₂,actualOrientedDual o H.g K₂]
 ∃ρ>0,∃s:ℝ,(s=1∨s= -1) ∧ Metric.ball p ρ⊆O ∧
 (∀j:Fin 4,∀i k:Ix4,ContDiffOn ℝ ∞ (fun z=>c30rTod6FourNativeRows g F (writtenKillingTwo g v) s j z i k) (Metric.ball p ρ)) ∧
 ∀z∈Metric.ball p ρ,0<z 0→0<z 1→X z∈H.outside ∧
 ∀j:Fin 4,c30rTod6FourNativeRows g F (writtenKillingTwo g v) s j z=restMassActualNativeSpacetimeTensorPull X (B j) z:=by
 classical
 intro K₂ B
 obtain ⟨ρ,rp,sub⟩:=Metric.mem_nhds_iff.mp (O.isOpen.mem_nhds po)
 let U:=Metric.ball p ρ
 let D:Set E:=U∩{z:E|0<z 0 ∧ 0<z 1}
 have du:D⊆O:=fun _ z=>sub z.1
 have od:IsOpen D:=Metric.isOpen_ball.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
 have cd:Convex ℝ D:=(convex_ball p ρ).inter (((convex_Ioi (0:ℝ)).linear_preimage (axisRead 0).toLinearMap).inter ((convex_Ioi (0:ℝ)).linear_preimage (axisRead 1).toLinearMap))
 have cl:p∈closure D:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room U Metric.isOpen_ball p (Metric.mem_ball_self rp) p0.ge p1.ge
 obtain ⟨y,yD⟩:D.Nonempty:=by by_contra h;rw [Set.not_nonempty_iff_eq_empty.mp h,closure_empty] at cl;exact cl
 have good(z:E)(hz:z∈D):=real z (du hz) hz.2.1 hz.2.2
 have live:MapsTo X D H.outside:=fun w h=>(good w h).2.1
 have xm:ContMDiffOn STModel STModel ∞ X D:=fun w h=>(good w h).1.contMDiffWithinAt
 have det(z:E)(hz:z∈D):(restMassActualNativeSpacetimeTensorPull X H.g z).det<0:=by rw [←(good z hz).2.2.1];exact nd z (du hz)
 obtain ⟨s,sgn,oldK,fx,kx,_,_⟩:=the_same_genuine_material_room_reads_both_components_of_the_original_Maxwell_corrected_Komar_tensor_on_every_pair_using_one_physical_Hodge_sign H o (fun _=>0) (fun _=>0) X D od cd.isPreconnected y yD xm live v (vs.mono du)
   (fun z hz=>(good z hz).2.2.2.2.1) det
 let h:=writtenKillingTwo g v
 let A:Fin 4→Cov2:=![F,writtenFixedHodge g F s,h,writtenFixedHodge g h s]
 have ks(i j:Ix4):ContDiffOn ℝ ∞ (fun y=>h y i j) O:=by
  intro y oy
  have one(k:Ix4):ContDiffAt ℝ ∞ (fun z=>writtenKillingOne g v z k) y:=
   (((((actual_chartMetricCLM_smooth g O gs) y oy).contDiffAt (O.isOpen.mem_nhds oy)).clm_apply
      (vs.contDiffAt (O.isOpen.mem_nhds oy))).clm_apply contDiffAt_const)
  have jet(k l:Ix4):ContDiffAt ℝ ∞ (fun z=>chartPartial (fun u=>writtenKillingOne g v u k) z l) y:=
    ((one k).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact ((jet j i).sub (jet i j)).contDiffWithinAt
 have sm(j:Fin 4)(i l:Ix4):ContDiffOn ℝ ∞ (fun z=>A j z i l) U:=by
  fin_cases j
  · exact (fs i l).mono sub
  · exact (norm_actual_written_fixed_Hodge_coefficients_CTop_on O g F s gs fs nd i l).mono sub
  · exact (ks i l).mono sub
  · exact (norm_actual_written_fixed_Hodge_coefficients_CTop_on O g h s gs ks nd i l).mono sub
 let G₀:=restMassActualNativeSpacetimeTensorPull X H.g
 let F₀:=restMassActualNativeSpacetimeTensorPull X H.F
 have eq(j:Fin 4)(z:E)(zd:z∈D):A j z=restMassActualNativeSpacetimeTensorPull X (B j) z:=by
  have gm:g z=G₀ z:=(good z zd).2.2.1
  have fm:F z=F₀ z:=(good z zd).2.2.2.1
  have h0:h z=restMassActualNativeSpacetimeTensorPull X K₂ z:=(good z zd).2.2.2.2.2
  have km:h z=writtenKillingTwo G₀ v z:=h0.trans (oldK zd).symm
  fin_cases j
  · exact fm
  · calc writtenFixedHodge g F s z=writtenFixedHodge G₀ F₀ s z:=by simp only [writtenFixedHodge_eq_physical,gm,fm]
         _=_:=fx zd
  · exact h0
  · calc writtenFixedHodge g h s z=writtenFixedHodge G₀ (writtenKillingTwo G₀ v) s z:=by simp only [writtenFixedHodge_eq_physical,gm,km]
         _=_:=kx zd
 refine ⟨ρ,rp,s,sgn,sub,sm,?_⟩
 intro z zu za zb
 have zd:z∈D:=⟨zu,za,zb⟩
 exact ⟨live zd,fun j=>eq j z zd⟩

/-- On an actual open spacelike graph the regular future unit normal obtained
from its own three true tangent columns gives *one* uniform first-order
estimate, on each compact seam part, for the moving-normal × moving-angular
components of the four original fields. The sign is the one fixed by the
original orientation on the connected positive quadrant, and no division by
the stationary Killing lapse occurs. -/
theorem c30rTod6_true_unit_normal_of_the_same_spacelike_odd_graph_pays_the_original_four_physical_flux_integrands_at_linear_radial_order
 (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)
 (X:E→M)(g F K:Cov2)(s μ ν:ℝ)(hand:s=1∨s= -1)
 (w:SpaceModel→ℝ)(U:Set SpaceModel)(openU:IsOpen U)(ws:ContDiffOn ℝ ∞ w U)
 (odd:∀z,w (actualGraphFaceReflect z)= -w z)
 (U₄:Set E)(sub:MapsTo (c30rTod6NullGraphEvent μ ν w) U U₄)
 (gS:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) U₄)
 (As:∀j:Fin 4,∀a b:Ix4,ContDiffOn ℝ ∞ (fun z=>c30rTod6FourNativeRows g F K s j z a b) U₄)
 (axisTime:SpaceModel→E)(At:ContDiffOn ℝ ∞ axisTime U)
 (D:Set SpaceModel)(compactD:IsCompact D)(iD:D⊆U)(zeroD:∀x∈D,x 0=0):
 let φ:=c30rTod6NullGraphEvent μ ν w
 let V:=c30rTod6NullTangentColumn μ ν w
 let B:=fun x=>chartB g (φ x)
 let n:=fun x=>actualNativeFiniteFaceFutureNormal (B x) (V x) (axisTime x)
 let Kom:=actualExteriorOne (fun q=>H.g q (H.T q))
 let RealB:Fin 4→MetricField M:=![H.F,actualOrientedDual o H.g H.F,Kom,actualOrientedDual o H.g Kom]
 (∀x∈U,∀a b,B x a b=B x b a) →
 (∀x∈U,∀a:Tangent,a≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram (B x) (V x)) a) →
 (∀x∈U,B x (axisTime x) (axisTime x)<0) →
 (∀q∈D,c30rTod6ActualTensorIsSplit (g (φ q)) ∧
   (∀v:E,v 0=0→v 1=0→v≠0→0<B q v v) ∧ c30rTod6PhysicalEndMixedRows g F K (φ q)) →
 (∀x∈U,0<φ x 0→0<φ x 1→ X (φ x)∈H.outside ∧
   ∀j:Fin 4,c30rTod6FourNativeRows g F K s j (φ x)=restMassActualNativeSpacetimeTensorPull X (RealB j) (φ x)) →
 ∃d>0,∃c≥0,∀q∈D,∀x:SpaceModel,‖x-q‖≤d→x 1=q 1→x 2=q 2→0<φ x 0→0<φ x 1→
 X (φ x)∈H.outside ∧ B x (n x) (n x)= -1 ∧ B x (n x) (axisTime x)<0 ∧
 ∀j:Fin 4,∀k:Fin 2,|chartB (restMassActualNativeSpacetimeTensorPull X (RealB j)) (φ x) (n x) (V x k.succ)|≤c*|x 0|:=by
 classical
 intro φ V B n Kom RealB sym pos tim ax phys
 obtain ⟨ps,vS⟩:=tod6_graph_cols_smooth openU μ ν w ws
 have bs:ContDiffOn ℝ ∞ B U:=(actual_chartMetricCLM_smooth g U₄ gS).comp ps sub
 have ns:ContDiffOn ℝ ∞ n U:=
   actual_native_the_true_regular_finite_face_normal_is_smooth_from_the_original_ambient_rank_Gram_and_its_tangent_columns
    U openU B V axisTime bs vS At sym pos tim
 let A:=c30rTod6FourNativeRows g F K s
 let L:SpaceModel→Fin 4→Fin 2→ℝ:=fun x j k=>chartB (A j) (φ x) (n x) (V x k.succ)
 have Ls:ContDiffOn ℝ ∞ L U:=contDiffOn_pi.mpr (fun j=>contDiffOn_pi.mpr (fun k=>
    (((actual_chartMetricCLM_smooth (A j) U₄ (As j)).comp ps sub).clm_apply ns).clm_apply (vS k.succ)))
 have normdata(x:SpaceModel)(hu:x∈U):B x (n x) (n x)= -1 ∧ B x (n x) (axisTime x)<0 ∧ ∀j:Ix3,B x (n x) (V x j)=0:=by
  have a:=actual_native_finite_face_normal_from_its_true_rank_Gram_is_unit_future_and_has_zero_stationary_lapse_when_the_actual_T_is_tangent
   (B x) (V x) (axisTime x) (sym x hu) (pos x hu) (tim x hu)
  exact ⟨a.2.1,a.2.2.1,a.2.2.2.1⟩
 let S₀:Submodule ℝ E:=(axisRead 0).ker ⊓ (axisRead 1).ker
 have isS(v:E):v∈S₀↔v 0=0∧v 1=0:=Iff.rfl
 have zeros(q:SpaceModel)(qd:q∈D):L q=0:=by
  have du: q∈U:=iD qd
  obtain ⟨c1,c2⟩:=c30rTod6_the_two_moving_angular_columns_at_the_real_seam_are_the_original_two_screen_columns μ ν w q (zeroD q qd) odd
       ((ws.contDiffAt (openU.mem_nhds du)).differentiableAt (by simp))
  have orth:= (normdata q du).2.2
  have he₂:B q (n q) (eAxis 2)=0:=by simpa only [show V q 1=eAxis 2 from c1] using orth 1
  have he₃:B q (n q) (eAxis 3)=0:=by simpa only [show V q 2=eAxis 3 from c2] using orth 2
  have orthAll(a:E)(ha:a∈S₀):B q (n q) a=0:=
    tod6_all_true_screen_orth (B q) (n q) he₂ he₃ a ((isS a).mp ha).1 ((isS a).mp ha).2
  have hv(k:Fin 2):V q k.succ∈S₀:=by
   apply (isS _).mpr
   fin_cases k
   · change V q 1 0=0 ∧ V q 1 1=0
     rw [show V q 1=eAxis 2 from c1];simp [eAxis]
   · change V q 2 0=0 ∧ V q 2 1=0
     rw [show V q 2=eAxis 3 from c2];simp [eAxis]
  obtain ⟨split,angular,mixed⟩:=ax q qd
  funext j k
  have van:=the_original_four_zero_rows_apply_to_the_full_physical_orthogonal_complement_of_that_exact_angular_tangent_plane
    g F K (φ q) s hand split angular mixed S₀ isS (n q) (V q k.succ) orthAll (hv k)
  fin_cases j
  · exact van.1
  · exact van.2.1
  · exact van.2.2.1
  · exact van.2.2.2
 obtain ⟨d,dp,C,cp,near⟩:=c30rTod6_compact_subset_gets_one_local_derivative_bound U D openU compactD iD L Ls
 refine ⟨d,dp,C*‖endUnitAxis 0‖,mul_nonneg cp (norm_nonneg _),?_⟩
 intro q qd x dist one two za zb
 obtain ⟨ux,rate⟩:=near q qd x dist
 rw [zeros q qd,sub_zero] at rate
 obtain ⟨live,eq⟩:=phys x ux za zb
 have normalized:=normdata x ux
 refine ⟨live,normalized.1,normalized.2.1,?_⟩
 have ray:x-q=x 0 • endUnitAxis 0:=by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [endUnitAxis,zeroD q qd,one,two]
 rw [ray,norm_smul,Real.norm_eq_abs] at rate
 intro j k
 have both:‖L x j k‖≤‖L x‖:=(norm_le_pi_norm (L x j) k).trans (norm_le_pi_norm (L x) j)
 have same:chartB (restMassActualNativeSpacetimeTensorPull X (RealB j)) (φ x) (n x) (V x k.succ)=L x j k:=by
  change chartB (restMassActualNativeSpacetimeTensorPull X (RealB j)) (φ x) (n x) (V x k.succ)=chartB (A j) (φ x) (n x) (V x k.succ)
  simp only [A,chartB_eval,←eq j]
 rw [same,←Real.norm_eq_abs]
 exact (both.trans rate).trans_eq (by ring)

private theorem tod6_quadratic_of_actual_graph_columns
 (B:E→L[ℝ]E→L[ℝ]ℝ)(V:Ix3→E)(sym:∀a b,B a b=B b a)(a:Tangent):
 B (∑i:Ix3,a i • V i) (∑i:Ix3,a i • V i)=spinPhysicalQuadratic (actualNativeFiniteFaceGram B V) a:=by
 unfold spinPhysicalQuadratic
 simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 change a i*(a j*B (V j) (V i))=B (V i) (V j)*a i*a j
 rw [sym (V j) (V i)];ring

private theorem tod6_actual_graph_gram_pays_angular_positivity
 (B:E→L[ℝ]E→L[ℝ]ℝ)(V:Ix3→E)(sym:∀a b,B a b=B b a)
 (pos:∀a:Tangent,a≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram B V) a)
 (c1:V 1=eAxis 2)(c2:V 2=eAxis 3):
 ∀a:E,a 0=0→a 1=0→a≠0→0<B a a:=by
 intro a a0 a1 na
 let c:Tangent:=![0,a 2,a 3]
 have r:a=∑i:Ix3,c i • V i:=by
  rw [Fin.sum_univ_three]
  change a=0 • V 0+a 2 • V 1+a 3 • V 2
  rw [zero_smul,zero_add,c1,c2]
  apply PiLp.ext;intro j
  fin_cases j <;> simp [eAxis,a0,a1]
 have cn:c≠0:=fun h=>na (r.trans (by rw [h];simp))
 calc 0<spinPhysicalQuadratic (actualNativeFiniteFaceGram B V) c:=pos c cn
      _=B (∑i:Ix3,c i • V i) (∑i:Ix3,c i • V i):=(tod6_quadratic_of_actual_graph_columns B V sym c).symm
      _=B a a:=by rw [←r]

/-- On its own odd graph, the actual seam event has *both* true normal labels zero. -/
private theorem tod6_actual_odd_graph_has_both_original_normal_coordinates_zero
 (μ ν:ℝ)(w:SpaceModel→ℝ)(q:SpaceModel)(zero:q 0=0)
 (odd:∀z,w (actualGraphFaceReflect z)= -w z):
 c30rTod6NullGraphEvent μ ν w q 0=0 ∧ c30rTod6NullGraphEvent μ ν w q 1=0:=by
 have fix:actualGraphFaceReflect q=q:=by
  apply PiLp.ext;intro i
  rw [actualGraphFaceReflect_slot]
  by_cases h:i=0
  · rw [h,zero,mul_zero]
  · simp [actualGraphFaceSign,h]
 have h:=odd q
 rw [fix] at h
 have wz:w q=0:=by linarith only [h]
 let z:=actualStationaryGraphWrittenInclusion w q
 have z0:z 0=0:=wz
 have z1:z 1=0:=zero
 change c30rTod6PhysicalNullRelabel μ ν z 0=0 ∧ c30rTod6PhysicalNullRelabel μ ν z 1=0
 simp [c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead,z0,z1]

/-- Start with the very same original signed finite spacetime room, not an
extra Hodge hand or four external extension hypotheses. All true odd future
unit normals of regular spacelike graphs in this room have the physical four
mixed conormal integrands O(|x¹|) on compact parts of their actual seam. -/
theorem c30rTod6_one_original_signed_finite_room_supplies_the_true_moving_unit_normal_four_conormal_rates_on_its_own_actual_odd_spacelike_section
 (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)(X:E→M)(g F:Cov2)(v:E→E)
 (O:Opens E)(p:E)(po:p∈O)(p0:p 0=0)(p1:p 1=0)(nd:∀z∈O,(g z).det<0)
 (gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
 (fs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>F z i j) O)(vs:ContDiffOn ℝ ∞ v O)
 (inv:actualGraphFaceMetricPull g=g)
 (ax:∀q∈O,q 0=0→q 1=0→c30rTod6PhysicalEndMixedRows g F (writtenKillingTwo g v) q)
 (real:∀z∈O,0<z 0→0<z 1→ ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside ∧
  g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull X H.F z ∧
  mfderiv STModel STModel X z (v z)=H.T (X z) ∧
  writtenKillingTwo g v z=restMassActualNativeSpacetimeTensorPull X (actualExteriorOne (fun q=>H.g q (H.T q))) z):
 let K₂:=actualExteriorOne (fun q=>H.g q (H.T q))
 let B₀:Fin 4→MetricField M:=![H.F,actualOrientedDual o H.g H.F,K₂,actualOrientedDual o H.g K₂]
 ∃ρ>0,Metric.ball p ρ⊆O ∧ ∀ (μ ν:ℝ)(w:SpaceModel→ℝ)(U D:Set SpaceModel)(T:SpaceModel→E),
 IsOpen U→ContDiffOn ℝ ∞ w U→(∀z,w (actualGraphFaceReflect z)= -w z)→
 MapsTo (c30rTod6NullGraphEvent μ ν w) U (Metric.ball p ρ)→
 ContDiffOn ℝ ∞ T U→IsCompact D→D⊆U→(∀q∈D,q 0=0)→
 let φ:=c30rTod6NullGraphEvent μ ν w
 let V:=c30rTod6NullTangentColumn μ ν w
 let B:=fun x=>chartB g (φ x)
 let n:=fun x=>actualNativeFiniteFaceFutureNormal (B x) (V x) (T x)
 (∀x∈U,∀a b,B x a b=B x b a)→
 (∀x∈U,∀a:Tangent,a≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram (B x) (V x)) a)→
 (∀x∈U,B x (T x) (T x)<0)→
 ∃d>0,∃L≥0,∀q∈D,∀x:SpaceModel,‖x-q‖≤d→x 1=q 1→x 2=q 2→0<φ x 0→0<φ x 1→
 X (φ x)∈H.outside ∧ B x (n x) (n x)= -1 ∧ B x (n x) (T x)<0 ∧
 ∀j:Fin 4,∀k:Fin 2,|chartB (restMassActualNativeSpacetimeTensorPull X (B₀ j)) (φ x) (n x) (V x k.succ)|≤L*|x 0|:=by
 classical
 intro K₂ B₀
 obtain ⟨ρ,rp,s,sgn,sub,sm,agree⟩:=
  c30rTod6_the_same_raw_physical_end_determines_the_single_signed_smooth_four_field_record_for_its_genuine_positive_quadrant H o X g F v O p po p0 p1 nd gs fs vs real
 refine ⟨ρ,rp,sub,?_⟩
 intro μ ν w U D T oU ws odd within ts dC dU d0 φ V B n sym pos tim
 apply c30rTod6_true_unit_normal_of_the_same_spacelike_odd_graph_pays_the_original_four_physical_flux_integrands_at_linear_radial_order H o X g F (writtenKillingTwo g v) s μ ν sgn w U oU ws odd _ within (fun i j=>(gs i j).mono sub) sm T ts D dC dU d0 sym pos tim
 · intro q qd
   have z:=tod6_actual_odd_graph_has_both_original_normal_coordinates_zero μ ν w q (d0 q qd) odd
   have zd:φ q∈O:=sub (within (dU qd))
   have r:actualGraphNormalRadius (φ q)=0:=by simp [actualGraphNormalRadius,φ,z.1,z.2]
   have co:=c30rTod6_the_two_moving_angular_columns_at_the_real_seam_are_the_original_two_screen_columns μ ν w q (d0 q qd) odd
    ((ws.contDiffAt (oU.mem_nhds (dU qd))).differentiableAt (by simp))
   exact ⟨c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis g (φ q) (actualFaceReflectLinear_fixes_axis _ r) inv,
    tod6_actual_graph_gram_pays_angular_positivity (B q) (V q) (sym q (dU qd)) (pos q (dU qd)) co.1 co.2,
    ax _ zd z.1 z.2⟩
 · intro x ux za zb
   exact agree _ (within ux) za zb

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_raw_physical_end_determines_the_single_signed_smooth_four_field_record_for_its_genuine_positive_quadrant
#print axioms EMClassification.C30RSeatEnds.c30rTod6_true_unit_normal_of_the_same_spacelike_odd_graph_pays_the_original_four_physical_flux_integrands_at_linear_radial_order
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_original_signed_finite_room_supplies_the_true_moving_unit_normal_four_conormal_rates_on_its_own_actual_odd_spacelike_section
