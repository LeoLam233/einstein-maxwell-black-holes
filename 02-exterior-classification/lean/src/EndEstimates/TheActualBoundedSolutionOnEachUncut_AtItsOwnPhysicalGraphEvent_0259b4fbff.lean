import C30RTod5TheSameTrueOrdinaryOrMixedFiniteZoomReadsTheExactOriginalCorotatingProductAtEachActualWrittenPoint
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

private theorem theActualSignedBoundedTimeFibreHasAGraphRoot6
 {T:Type*}[TopologicalSpace T](u:T→ᵇℝ)(B σ:ℝ)(ub:‖u‖≤B)(ss:σ^2=1)
 (p:ℝ→T)(pc:ContinuousOn p (Icc (-B) B)):
 ∃t∈Icc (-B) B,σ*t=u (p t):=by
 have non:0≤B:=(norm_nonneg u).trans ub
 have price(t:ℝ):-B≤u (p t) ∧ u (p t)≤B:=by
   apply abs_le.mp
   exact (show |u (p t)|≤‖u‖ by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (p t)).trans ub
 let F:=fun t:ℝ=>σ*t-u (p t)
 have fc:ContinuousOn F (Icc (-B) B):=(continuous_const.mul continuous_id).continuousOn.sub (u.continuous.comp_continuousOn pc)
 have orient:(σ-1)*(σ+1)=0:=by nlinarith
 rcases mul_eq_zero.mp orient with pos|neg
 · have sig:σ=1:=by linarith
   have rng:0∈Icc (F (-B)) (F B):=by
     dsimp only [F];rw [sig,one_mul,one_mul]
     exact ⟨sub_nonpos.mpr (price (-B)).1,sub_nonneg.mpr (price B).2⟩
   obtain ⟨t,ht,eq⟩:=intermediate_value_Icc (a:=-B) (b:=B) (by linarith) fc rng
   exact ⟨t,ht,sub_eq_zero.mp eq⟩
 · have sig:σ= -1:=by linarith
   have rng:0∈Icc (-F (-B)) (-F B):=by
     change -(σ*(-B)-u (p (-B)))≤0 ∧ 0≤ -(σ*B-u (p B))
     rw [sig];constructor <;> linarith [(price (-B)).2,(price B).1]
   obtain ⟨t,ht,eq⟩:=intermediate_value_Icc (a:=-B) (b:=B) (by linarith) fc.neg rng
   refine ⟨t,ht,sub_eq_zero.mp ?_⟩
   change -F t=0 at eq
   exact neg_eq_zero.mp eq

/-- The true positive inclusion in the particular compact double is used
at every time. The actual physical chart may rotate the angle through the
entire compact angular carrier. Boundedness of the original compact solution
covers every fixed radius and receiving angle; no pre-existing roof or
surjectivity of a spatial projection is an input. -/
theorem c30rTod6_the_true_bounded_compact_filling_solution_meets_each_saturated_material_time_fiber_at_its_own_literal_uncut_positive_copy_and_its_true_original_product_event
 (N:RestActualOriginalPhysicalEndReceipt H τ)(K:Set Q)(d:K→ℝ)
 (pageMap:OpenPartialHomeomorph Q (ActualFillingDouble d))
 (keep:pageMap.source⊆K)(copy:∀ q (h:q∈pageMap.source),pageMap q=actualFillingDoubleIncl d true ⟨q,keep h⟩)
 (u:ActualFillingDouble d→ᵇℝ)(B σ:ℝ)(ub:‖u‖≤B)(ss:σ^2=1)
 (e:OpenPartialHomeomorph Q (ℝ×C))(P:StationaryFlow C)(l:ℝ)(w:C)(Y:ℝ→M)
 (flow:Continuous (fun t:ℝ=>P.eval (-t) w))
 (collar:∀y:C,(l,y)∈e.target ∧ e.symm (l,y)∈pageMap.source):
 let q:=fun t:ℝ=>e.symm (l,P.eval (-t) w)
 (∀t∈Icc (-B) B,Y t=(N.product (σ*t,q t)).val)→
 ∃(t:ℝ)(_ht:t∈Icc (-B) B)(hit:q t∈K),let p:=actualFillingDoubleIncl d true ⟨q t,hit⟩
    σ*t=u p ∧ Y t=(N.product (u p,q t)).val:=by
 intro q read
 have qs(t:ℝ):q t∈pageMap.source:=(collar _).2
 have curve:Continuous q:=e.continuousOn_symm.comp_continuous (continuous_const.prodMk flow) (fun t=>(collar _).1)
 have page:Continuous (pageMap∘q):=pageMap.continuousOn.comp_continuous curve (fun t=>qs t)
 obtain ⟨t,ht,root⟩:=theActualSignedBoundedTimeFibreHasAGraphRoot6 u B σ ub ss (pageMap∘q) page.continuousOn
 refine ⟨t,ht,keep (qs t),?_⟩;intro p
 have price:σ*t=u p:=root.trans (congrArg u (copy _ (qs t)))
 exact ⟨price,(read t ht).trans (congrArg (fun a:ℝ=>(N.product (a,q t)).val) price)⟩

/-- The actual ordinary nonzero-surface-gravity physical chart retains its
two unequal normal rulers, original sign and rotating material angle. -/
theorem c30rTod6_every_spatial_point_of_the_genuine_ordinary_positive_finite_zoom_is_on_the_actual_uncut_native_solution_at_one_of_its_true_bounded_physical_times
 [ChartedSpace Ω C](N:RestActualOriginalPhysicalEndReceipt H τ)(K:Set Q)(d:K→ℝ)
 (pageMap:OpenPartialHomeomorph Q (ActualFillingDouble d))(keep:pageMap.source⊆K)
 (copy:∀ q (hq:q∈pageMap.source),pageMap q=actualFillingDoubleIncl d true ⟨q,keep hq⟩)
 (u:ActualFillingDouble d→ᵇℝ)(B:ℝ)(ub:‖u‖≤B)
 (e:OpenPartialHomeomorph Q (ℝ×C))(J:ℝ→ℝ×C→M)(P:StationaryFlow C)(κ σ l η ε:ℝ)(kp:0<κ)(ss:σ^2=1)
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
 (i:C)(y:Ω)(x:V):
 let a:=chartAt Ω i;let μ:=Real.sqrt (κ/2)
 let r:=c30rTod5FiniteZoomSpaceRadius ε x;let m:=c30rTod5FiniteZoomSpaceAngle y ε x
 let z:=fun t:ℝ=>actualAxisRepack.symm (t,x)
 let Y:=fun t:ℝ=>actualArmSpacetimeRead J κ i (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ μ⁻¹ κ (z t))
 let q:=fun t:ℝ=>e.symm (-Real.log r,P.eval (-t) (a.symm m))
 0<r→l< -Real.log r→(κ/2)*r^2<η→m∈a.target→
 Continuous (fun t:ℝ=>P.eval (-t) (a.symm m))→
 (∀y:C,(-Real.log r,y)∈e.target ∧ e.symm (-Real.log r,y)∈pageMap.source)→
 ∃(t:ℝ)(_ht:t∈Icc (-B) B)(hit:q t∈K),let p:=actualFillingDoubleIncl d true ⟨q t,hit⟩
   σ*t=u p ∧ Y t=(N.product (u p,q t)).val:=by
 intro a μ r m z Y q rp late small room cf collar
 apply c30rTod6_the_true_bounded_compact_filling_solution_meets_each_saturated_material_time_fiber_at_its_own_literal_uncut_positive_copy_and_its_true_original_product_event N K d pageMap keep copy u B σ ub ss e P (-Real.log r) (a.symm m) Y cf collar
 intro t ht
 obtain ⟨t0,rad,angle⟩:=c30rTod5_the_actual_material_radius_and_angle_of_a_finite_zoom_do_not_depend_on_its_tilted_height (fun _:V=>t) x ε y
 change axisRead 0 (z t)=t at t0
 change c30rTod5FiniteZoomMaterialRadius ε (z t)=r at rad
 change c30rTod5FiniteZoomMaterialAngle y ε (z t)=m at angle
 have match_:=c30rTod5_the_literal_ordinary_gaussian_zoom_reads_the_same_rebased_orbit_and_clock_at_every_point_of_its_actual_positive_window N e J P κ σ l η ε kp ss flight event i y (z t)
 dsimp only at match_
 rw [rad,t0,angle] at match_
 exact match_ rp late small room

/-- Both partly missing and wholly attained mixed components use the
real retained angle and their real open positive writer throughout the
bounded time window; no event at the virtual corner is introduced. -/
theorem c30rTod6_every_spatial_point_of_either_actual_mixed_finite_zoom_is_on_the_original_compact_positive_solution_at_a_true_bounded_normal_time
 {D:Type*}[TopologicalSpace D](N:RestActualOriginalPhysicalEndReceipt H τ)(K:Set Q)(d:K→ℝ)
 (pageMap:OpenPartialHomeomorph Q (ActualFillingDouble d))(keep:pageMap.source⊆K)
 (copy:∀ q (hq:q∈pageMap.source),pageMap q=actualFillingDoubleIncl d true ⟨q,keep hq⟩)
 (u:ActualFillingDouble d→ᵇℝ)(B:ℝ)(ub:‖u‖≤B)
 (e:OpenPartialHomeomorph Q (ℝ×C))(mark:C≃ₜD)(J:Ω×D→M)(κ η l ε:ℝ)(P:StationaryFlow C)
 (flight:∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (J ((r,r),mark w))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t w)))
 (event:∀s>l,∀w,(N.product (0,e.symm (s,w))).val=J ((Real.exp (-s),Real.exp (-s)),mark w))
 (i:D)(A:OriginalCountedPhysicalRindlerPatch H J κ i)(y:Ω)(x:V):
 let a:=mark.toOpenPartialHomeomorph.trans A.θ
 let r:=c30rTod5FiniteZoomSpaceRadius ε x;let m:=c30rTod5FiniteZoomSpaceAngle y ε x
 let z:=fun t:ℝ=>actualAxisRepack.symm (t,x)
 let Z:=fun t:ℝ=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape 1 1 κ (z t)
 let q:=fun t:ℝ=>e.symm (-Real.log r,P.eval (-t) (a.symm m))
 r∈Ioo 0 η→l< -Real.log r→
 Continuous (fun t:ℝ=>P.eval (-t) (a.symm m))→
 (∀w:C,(-Real.log r,w)∈e.target ∧ e.symm (-Real.log r,w)∈pageMap.source)→
 (∀t∈Icc (-B) B,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η ∧ Z t∈A.O)→
 ∃(t:ℝ)(_ht:t∈Icc (-B) B)(hit:q t∈K),let p:=actualFillingDoubleIncl d true ⟨q t,hit⟩
   t=u p ∧ A.X (Z t)=(N.product (u p,q t)).val:=by
 intro a r m z Z q small late cf collar window
 have existence:=c30rTod6_the_true_bounded_compact_filling_solution_meets_each_saturated_material_time_fiber_at_its_own_literal_uncut_positive_copy_and_its_true_original_product_event N K d pageMap keep copy u B 1 ub (by norm_num) e P (-Real.log r) (a.symm m) (fun t=>A.X (Z t)) cf collar
 simp only [one_mul] at existence
 apply existence
 intro t ht
 obtain ⟨t0,rad,angle⟩:=c30rTod5_the_actual_material_radius_and_angle_of_a_finite_zoom_do_not_depend_on_its_tilted_height (fun _:V=>t) x ε y
 change axisRead 0 (z t)=t at t0
 change c30rTod5FiniteZoomMaterialRadius ε (z t)=r at rad
 change c30rTod5FiniteZoomMaterialAngle y ε (z t)=m at angle
 have match_:=c30rTod5_the_literal_mixed_normal_zoom_reads_the_same_marked_orbit_and_clock_at_every_point_of_its_actual_positive_window N e mark J κ η l ε P flight event i A y (z t)
 dsimp only at match_
 rw [rad,t0,angle] at match_
 exact match_ small late (window t ht).1 (window t ht).2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_bounded_compact_filling_solution_meets_each_saturated_material_time_fiber_at_its_own_literal_uncut_positive_copy_and_its_true_original_product_event
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_spatial_point_of_the_genuine_ordinary_positive_finite_zoom_is_on_the_actual_uncut_native_solution_at_one_of_its_true_bounded_physical_times
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_spatial_point_of_either_actual_mixed_finite_zoom_is_on_the_original_compact_positive_solution_at_a_true_bounded_normal_time
