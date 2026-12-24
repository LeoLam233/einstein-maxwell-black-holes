import C30RSeatEndsTheTrueCompleteAngularBodyMakesOneFiniteRindlerCoverWithOneActualWidthAndUniformCurvatureAndSharpTwoFieldOrdersForAllOfItsPresentAndOmittedCorners
import C30RSeatEndsTheGenuineNamedGaussianFlightOnAPartlyUnattainedEndPaysAllBalancedMetricAndFaradayRemaindersOnTheSameOriginalNormalsBeforeAnyVertexIsIdentifiedWithSpacetimeR2
open Set Filter Function Metric TopologicalSpace Matrix
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) ∞ C]

private theorem scaleColumns(a:ℝ)(i:Ix4):gncActualFourQuadrantBoostCL a (eAxis i)=actualFaceBoostScalar a i • eAxis i:=by
 have e:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a 0
 rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a 0).fderiv] at e
 fin_cases i
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.2

theorem both_actual_tensors_have_their_one_sided_boost_weight_on_each_genuine_positive_point_near_a_closed_angular_mark
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(time a:ℝ)(gt:1<a)
 (O:Opens E)(G F:Cov2)
 (smooth:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O ∧ ContDiffOn ℝ ∞ (fun z=>F z i j) O)
 (physical:∀z∈O,0<z 0→0<z 1→PhysicalRegularAt X z ∧
    G z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull X H.F z)
 (motion:∀z∈O,gncActualFourQuadrantBoostCL a z∈O→0<z 0→0<z 1→
      X (gncActualFourQuadrantBoostCL a z)=H.flow.eval time (X z))
 (K:Set E)(sub:K⊆O)(axis:∀y∈K,y 0=0 ∧ y 1=0):
 ∀y∈K,∀i j:Ix4,∀ᶠ z in 𝓝 y,0<z 0→0<z 1→
   G z i j=actualFaceBoostScalar a i*actualFaceBoostScalar a j*G (gncActualFourQuadrantBoostCL a z) i j ∧
   F z i j=actualFaceBoostScalar a i*actualFaceBoostScalar a j*F (gncActualFourQuadrantBoostCL a z) i j:=by
 have ap:0<a:=zero_lt_one.trans gt
 let B:=gncActualFourQuadrantBoostCL a
 let V:Set E:=(O:Set E)∩B ⁻¹' (O:Set E)
 have vo:IsOpen V:=O.isOpen.inter (O.isOpen.preimage B.continuous)
 have pos(z:E):let q:=B z; q 0=a*z 0 ∧ q 1=z 1/a ∧ q 2=z 2 ∧ q 3=z 3:=by
   rw [show B z=gncActualFourQuadrantBoost a z from gnc_actual_four_quadrant_boost_is_same_linear_map a z]
   exact gnc_actual_four_quadrant_boost_reads_all_coordinates a z
 have goodPos(z:E)(ha:0<z 0)(hb:0<z 1):0<B z 0 ∧ 0<B z 1:=by
   obtain ⟨p,q,_,_⟩:=pos z
   exact ⟨p.symm ▸ mul_pos ap ha,q.symm ▸ div_pos hb ap⟩
 have left(z:E)(zv:z∈V)(ha:0<z 0)(hb:0<z 1):PhysicalRegularAt X (B z) ∧ PhysicalRegularAt X z:=
   ⟨(physical _ zv.2 (goodPos z ha hb).1 (goodPos z ha hb).2).1,(physical z zv.1 ha hb).1⟩
 have raw(z:E)(zv:z∈V)(ha:0<z 0)(hb:0<z 1):
   G (B z)=restMassActualNativeSpacetimeTensorPull X H.g (B z) ∧ F (B z)=restMassActualNativeSpacetimeTensorPull X H.F (B z) ∧
   G z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull X H.F z:=by
   obtain ⟨_,g,f⟩:=physical _ zv.2 (goodPos z ha hb).1 (goodPos z ha hb).2
   exact ⟨g,f,(physical z zv.1 ha hb).2⟩
 have step(z:E)(zv:z∈V)(ha:0<z 0)(hb:0<z 1):X (B z)=H.flow.eval time (X z):=motion z zv.1 zv.2 ha hb
 have good(y:E)(hy:y∈K):0≤y 0 ∧ 0≤y 1 ∧ B y=y:=by
   obtain ⟨h₀,h₁⟩:=axis y hy
   exact ⟨ge_of_eq h₀,ge_of_eq h₁,(gnc_actual_four_quadrant_boost_is_same_linear_map a y).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a y h₀ h₁)⟩
 have inv(y:E)(hy:y∈K)(u v:Ix4):∀ᶠ z in 𝓝 y,0<z 0→0<z 1→
   G z u v=actualFaceBoostScalar a u*actualFaceBoostScalar a v*G (B z) u v ∧
   F z u v=actualFaceBoostScalar a u*actualFaceBoostScalar a v*F (B z) u v:=by
   have yv:y∈V:=⟨sub hy,show B y∈O by rw [(good y hy).2.2];exact sub hy⟩
   filter_upwards [vo.mem_nhds yv] with z zv
   intro ha hb
   have ct(p:E)(hp:p∈O)(j k:Ix4):=
     And.intro (((smooth j k).1.contDiffAt (O.isOpen.mem_nhds hp)).continuousAt)
       (((smooth j k).2.contDiffAt (O.isOpen.mem_nhds hp)).continuousAt)
   have pr:=the_same_true_stationary_quadrant_identification_transports_both_completed_physical_tensors_to_the_entire_closed_corner_without_placing_its_origin_in_M
     H time V vo X X B G F G F left step raw (fun _ _=>B.contDiff.contDiffAt)
     z zv ha.le hb.le (ct _ zv.2) (ct _ zv.1) (eAxis u) (eAxis v)
   have tensorRow(g:Cov2)(h:immersionMetric g B z (eAxis u) (eAxis v)=chartB g z (eAxis u) (eAxis v)):
      g z u v=actualFaceBoostScalar a u*actualFaceBoostScalar a v*g (B z) u v:=by
     change chartB g (B z) (fderiv ℝ B z (eAxis u)) (fderiv ℝ B z (eAxis v))=_ at h
     rw [B.fderiv,scaleColumns,scaleColumns] at h
     simp only [map_smul,_root_.smul_apply,smul_eq_mul,chartB_axes] at h
     rw [←h];ring
   exact ⟨tensorRow _ pr.1,tensorRow _ pr.2⟩
 exact inv


theorem the_actual_counted_rindler_patch_derives_the_vanishing_of_both_true_normal_second_fundamental_coefficients_and_the_timelike_physical_time_leg_at_all_stationary_translates
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 (κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')(A:OriginalCountedPhysicalRindlerPatch H G κ i)
 (ret:∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,
    H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y)):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 (∀b c:Ix4,(b=2∨b=3)→(c=2∨c=3)→christoffel A.g x 0 b c=0 ∧ christoffel A.g x 1 b c=0) ∧
 ∀ᶠ z in 𝓝 x,0<z 0→0<z 1→∀s:ℝ,let h:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘A.X) H.g
   chartB h z (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)< -(1/2:ℝ):=by
 classical
 intro x
 have z0:x 0=0:=by simp [x,c30rTod5LiftArmScreen,eAxis]
 have z1:x 1=0:=by simp [x,c30rTod5LiftArmScreen,eAxis]
 have xo:x∈A.O:=A.in_chart (A.foot i A.center)
 let O:Opens E:=⟨(A.O:Set E) ∩ {z:E|z 0<d ∧ z 1<d},A.O.isOpen.inter ((isOpen_lt (axisRead 0).continuous continuous_const).inter (isOpen_lt (axisRead 1).continuous continuous_const))⟩
 have ox:x∈O:=⟨xo,z0.symm ▸ dp,z1.symm ▸ dp⟩
 have eqn(z:E)(hz:z∈O)(ha:0<z 0)(hb:0<z 1):A.X z=G ((z 0,z 1),A.θ.symm (z 2,z 3)):=(A.positive_room z hz.1 ha hb).2.2.1
 have move(z:E)(hz:z∈O)(hB:gncActualFourQuadrantBoostCL a z∈O)(ha:0<z 0)(hb:0<z 1):
   A.X (gncActualFourQuadrantBoostCL a z)=H.flow.eval T (A.X z):=by
   let F:=gncActualFourQuadrantBoostCL a
   have val:F z 0=a*z 0 ∧ F z 1=z 1/a ∧ F z 2=z 2 ∧ F z 3=z 3:=by
     rw [show F z=gncActualFourQuadrantBoost a z from gnc_actual_four_quadrant_boost_is_same_linear_map a z]
     exact gnc_actual_four_quadrant_boost_reads_all_coordinates a z
   obtain ⟨v0,v1,v2,v3⟩:=val
   have ap:=zero_lt_one.trans gt
   have h₀:0<F z 0:=v0.symm ▸ mul_pos ap ha
   have h₁:0<F z 1:=v1.symm ▸ div_pos hb ap
   have p:(z 0,z 1)∈truePositiveNormalSquare d:=⟨⟨ha,hz.2.1⟩,hb,hz.2.2⟩
   have pp:(a*z 0,z 1/a)∈truePositiveNormalSquare d:=⟨⟨mul_pos ap ha,v0 ▸ hB.2.1⟩,div_pos hb ap,v1 ▸ hB.2.2⟩
   rw [eqn z hz ha hb,eqn _ hB h₀ h₁]; change G ((F z 0,F z 1),A.θ.symm (F z 2,F z 3))=_
   rw [v0,v1,v2,v3];exact (ret _ p pp _).symm

 let g:=A.g
 have inv:=both_actual_tensors_have_their_one_sided_boost_weight_on_each_genuine_positive_point_near_a_closed_angular_mark H A.X T a gt O g A.f
   (fun j k=>⟨((A.smooth j k).1).mono (show (O:Set E)⊆A.O from inter_subset_left),((A.smooth j k).2).mono (show (O:Set E)⊆A.O from inter_subset_left)⟩)
   (fun z h a b=>by obtain ⟨rk,_,_,gr,ef⟩:=A.positive_room z h.1 a b;exact ⟨rk,gr,ef⟩) move {x}
   (singleton_subset_iff.mpr ox) (fun y hy=>by rcases mem_singleton_iff.mp hy with rfl;exact ⟨z0,z1⟩) x (mem_singleton _)
 have fix:gncActualFourQuadrantBoostCL a x=x:=(gnc_actual_four_quadrant_boost_is_same_linear_map a x).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a x z0 z1)
 have zero(j k n:Ix4)(par:actualGraphFaceMetricSign j*actualGraphFaceMetricSign k*actualGraphFaceMetricSign n= -1):
     chartPartial (fun z=>g z j k) x n=0:=by
   let A0:=actualFaceBoostScalar a j*actualFaceBoostScalar a k
   have J:=the_positive_quadrant_return_at_a_possibly_missing_origin_pays_the_closed_value_and_both_normal_derivatives_of_every_actual_stationary_radial_angular_coframe_word
       0 0 A0 a O (fun z=>g z j k) (((A.smooth j k).1).mono (show (O:Set E)⊆A.O from inter_subset_left)) x ox z0.ge z1.ge fix
       ((inv j k).mono (fun z h za zb=>(h za zb).1)) []
   let v:=chartPartial (fun z=>g z j k) x n
   have h:v=([j,k,n].map (actualFaceBoostScalar a)).prod*v:=by
     have jn : v=A0*actualFaceBoostScalar a n*v:=J.2 n
     simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,A0,←mul_assoc] using jn
   have p:=actualFace_boost_invariant_coefficient_even a v gt [j,k,n] h
   have pp:v= -v:=by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←mul_assoc,par,neg_one_mul] using p
   change v=0;linarith only [pp]
 have b0(j:Ix4):g x 0 j=if j=1 then (1:ℝ)/2 else 0:=by
   rw [←chartB_axes g x 0 j,A.true_block.1];fin_cases j <;>norm_num [eAxis,c30rTod5LiftArmScreen]
 have b1(j:Ix4):g x 1 j=if j=0 then (1:ℝ)/2 else 0:=by
   rw [←chartB_axes g x 1 j,A.true_block.1];fin_cases j <;>norm_num [eAxis,c30rTod5LiftArmScreen]
 have diag(j k:Ix4):(∑l:Ix4,g x j l*(g x)⁻¹ l k)=(1:Matrix Ix4 Ix4 ℝ) j k:=
   congrArg (fun F:Matrix Ix4 Ix4 ℝ=>F j k) (Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (A.det x xo).ne))
 have inv0(k:Ix4):(g x)⁻¹ 0 k=if k=1 then 2 else 0:=by
   have z:=diag 1 k;simp [b1,ite_mul,Matrix.one_apply,eq_comm] at z
   by_cases h:k=1 <;>simp [h] at z ⊢ <;>linarith only [z]
 have inv1(k:Ix4):(g x)⁻¹ 1 k=if k=0 then 2 else 0:=by
   have z:=diag 0 k;simp [b0,ite_mul,Matrix.one_apply,eq_comm] at z
   by_cases h:k=0 <;>simp [h] at z ⊢ <;>linarith only [z]
 constructor
 · intro b c hb hc
   have low(n:Ix4)(hn:n=0∨n=1):
     chartPartial (fun z=>g z n c) x b+chartPartial (fun z=>g z n b) x c-chartPartial (fun z=>g z b c) x n=0:=by
     have sb:actualGraphFaceMetricSign b=1:=by rcases hb with rfl|rfl <;>rfl
     have sc:actualGraphFaceMetricSign c=1:=by rcases hc with rfl|rfl <;>rfl
     have sn:actualGraphFaceMetricSign n= -1:=by rcases hn with rfl|rfl <;>rfl
     rw [zero n c b (by rw [sn,sc,sb];norm_num),zero n b c (by rw [sn,sb,sc];norm_num),zero b c n (by rw [sb,sc,sn];norm_num)]
     norm_num
   change christoffel g x 0 b c=0 ∧ christoffel g x 1 b c=0
   constructor
   · unfold christoffel;simp [inv0,ite_mul,low 1 (Or.inr rfl)]
   · unfold christoffel;simp [inv1,ite_mul,low 0 (Or.inl rfl)]
 · let h:=eAxis 0-eAxis 1
   have center:chartB g x h h= -1:=by
     rw [A.true_block.1];norm_num [h,eAxis,c30rTod5LiftArmScreen]
   have sc:ContinuousAt (fun z:E=>chartB g z h h) x:=by
     simp only [h,map_sub,ContinuousLinearMap.sub_apply,chartB_axes]
     have ca(j k:Ix4):ContinuousAt (fun z=>g z j k) x:=((A.smooth j k).1.continuousOn.continuousAt (A.O.isOpen.mem_nhds xo))
     exact ((ca 0 0).sub (ca 1 0)).sub ((ca 0 1).sub (ca 1 1))
   have inside:∀ᶠ z in 𝓝 x,chartB g z h h< -(1/2:ℝ):=sc.eventually (Iio_mem_nhds (by change chartB g x h h< -(1/2:ℝ);rw [center];norm_num))
   filter_upwards [inside,A.O.isOpen.mem_nhds xo] with z hz zo ap bp s
   have id:=a_stationary_translate_of_every_original_material_room_reads_the_same_two_physical_fields_in_its_unchanged_coordinate_columns H A.X s
   obtain ⟨_,_,_,gr,_⟩:=A.positive_room z zo ap bp
   dsimp only;rw [id.1]
   change chartB (restMassActualNativeSpacetimeTensorPull A.X H.g) z h h< -(1/2:ℝ)
   simpa only [chartB,←gr] using hz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_counted_rindler_patch_derives_the_vanishing_of_both_true_normal_second_fundamental_coefficients_and_the_timelike_physical_time_leg_at_all_stationary_translates
