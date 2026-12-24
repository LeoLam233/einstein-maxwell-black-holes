import C30RSeatEndsAnOrdinaryPointOfTheRealSectionOnAMaterialAxisIsAtAStrictlyPositiveAffineRadiusInEveryObserverAndItsTrueTerminalNullTangentCrossesTheSamePhysicalDefiningFunctionR5
import C30RSeatEndsTheActualCompactMarkedBodyOwnsOneObserverWhoseTwoReadingsAreUsedByItsTrueZeroSectionInverse
import C30RSeatEndsTheTrueSignedNormalInverseAtAnActualRimPointCoversEveryNearbyLabelledSectionEventByItsOwnPositiveRecutAtAnArbitrarilySmallProductRadiusR4
import C30RSeatEndsEveryPositiveDoubleRayEntersTheSamePhysicalExterior
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- In an arbitrary, actual material observer frame, its small positive
diagonal at a fixed angle approaches the correct SEPARATED exterior,
not just the common spacetime point of possibly two different labels. -/
private theorem material_positive_diagonal_enters_this_original_label
    {H:ClassificationInput (M:=M) (S:=S)}
    (m:H.originalPhysicalSeparatedDoubleSurface)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(read:SameOriginalMaterialObserverLegReading H A h m):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun z:X=>z.val.point
    let k:=fun z:X=>(A z).gaugedOutgoing (h z);let n:=fun z:X=>(A z).gaugedIncoming (h z)
    Tendsto (fun t:ℝ=>H.actualExpBase (originalCornerNormalPhase q k n m t t)) (𝓝[>] 0) m.val.germ:=by
  intro X q k n
  let B:=A m;let Y:=OriginalCornerTransversePlane B.room.axis
  let e:=extChartAt STModel m.val.point;let Q:=B.room.actualAngularLipImmersion
  let col:=fun (s:Bool)(y:Y)=>fderiv ℝ (e∘(B.foot s).flow) (y,0) ((0,1):Y×ℝ)
  let F:=fun z:ℝ×ℝ×Y=>H.actualExpBase (Q z.2.2,chartBackward m.val.point (Q z.2.2) (z.1 • col true z.2.2+z.2.1 • col false z.2.2))
  obtain ⟨α,β,_,_,ap,bp,ct,_,real⟩:=read
  let d:=fun t:ℝ=>(t*α 0,t*β 0,(0:Y))
  have dc:Continuous d:=(continuous_id.mul continuous_const).prodMk ((continuous_id.mul continuous_const).prodMk continuous_const)
  have zero:d 0=0:=by simp only [d,zero_mul];rfl
  have small:Tendsto d (𝓝[>] (0:ℝ)) (𝓝 0):=zero ▸ (dc.tendsto 0).mono_left nhdsWithin_le_nhds
  have row:∀t:ℝ,H.actualExpBase (originalCornerNormalPhase q k n m t t)=F (d t):=by
    intro t
    have eq:=real.self_of_nhds t t
    rw [ct] at eq
    change H.actualExpBase (originalCornerNormalPhase q k n m t t) = H.actualExpBase
      (Q 0,chartBackward m.val.point (Q 0) ((t*α 0) • col true 0+(t*β 0) • col false 0))
    apply congrArg (fun V : M × SpaceTimeModel => H.actualExpBase V)
    rw [mul_smul,mul_smul]
    first | exact eq | (convert! eq using 1 <;> rfl)
  obtain ⟨center,interior⟩:=every_nearby_positive_pair_of_real_outward_affine_readings_enters_the_actual_selected_physical_wedge_in_the_original_two_normal_exponential B
  rw [B.germ]
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (center.comp small).congr' (Eventually.of_forall (fun t=>(row t).symm))
  · filter_upwards [small.eventually interior,self_mem_nhdsWithin] with t ir pos
    rw [row]
    exact ir (mul_pos pos ap) (mul_pos pos bp)

/-- The local signed-chart reader of an ordinary mark needs only a tiny
positive ray: add the same positive epsilon to both old readings. This
ray stays in the actual DOC since its product radius tends to zero and
the full ordered normal logarithm is a physical interior fibre. -/
private theorem material_positive_diagonal_off_an_ordinary_axis_enters_the_actual_DOC
    {H:ClassificationInput (M:=M) (S:=S)}{C:Type*}[TopologicalSpace C]
    (F:ℝ×ℝ×C→M)(w:C→ℝ)(l:ActualS1OriginalLabel H)(full:l.germ=𝓝[H.outside] l.point)
    (u v:ℝ)(c:C)(up:0≤u)(vp:0≤v)(edge:u*v=0)
    (eq:F (u,v,c)=l.point)(room:MaterialRoomAt F (u,v,c))(d:ℝ)(dp:0<d)
    (outside:∀r∈Ioo 0 d,∀k:ℝ,∀m:C,F (r*Real.exp (k+w m),r*Real.exp (-(k+w m)),m)∈H.outside):
    Tendsto (fun s:ℝ=>F (u+s,v+s,c)) (𝓝[>] 0) l.germ:=by
  let ψ:=fun s:ℝ=>(u+s,v+s,c)
  have pc:Continuous ψ:=(continuous_const.add continuous_id).prodMk ((continuous_const.add continuous_id).prodMk continuous_const)
  have zero:ψ 0=(u,v,c):=by simp only [ψ,add_zero]
  obtain ⟨E,zs,chart⟩:=room
  have fc:ContinuousAt F (u,v,c):=(E.continuousAt zs).congr_of_eventuallyEq chart
  have pp:Tendsto ψ (𝓝[>] (0:ℝ)) (𝓝 (u,v,c)):=zero ▸ (pc.tendsto 0).mono_left nhdsWithin_le_nhds
  let r:=fun s:ℝ=>Real.sqrt ((u+s)*(v+s))
  have r0:r 0=0:=by simp only [r,add_zero,edge,Real.sqrt_zero]
  have cr:Continuous r:=Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul (continuous_const.add continuous_id))
  have rt:Tendsto r (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have rt₀ : Tendsto r (𝓝[>] (0:ℝ)) (𝓝 (r 0)) :=
      (cr.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[Ioi (0:ℝ)] (0:ℝ) ≤ 𝓝 0)
    simpa only [r0] using rt₀
  rw [full]
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact eq ▸ fc.tendsto.comp pp
  · filter_upwards [rt.eventually (Iio_mem_nhds dp),self_mem_nhdsWithin] with s rs sp
    have c₁:=add_pos_of_nonneg_of_pos up sp
    have c₂:=add_pos_of_nonneg_of_pos vp sp
    have rp:0<r s:=Real.sqrt_pos_of_pos (mul_pos c₁ c₂)
    have written:=positive_normal_pair_is_its_true_radius_and_balanced_log w (u+s) (v+s) c c₁ c₂
    exact (congrArg F written) ▸ outside (r s) ⟨rp,rs⟩ (Real.log ((u+s)/r s)-w c) c

/-- For one compact material body and its exact old-mark incidence, the
closed physical reconstruction covers a full genuine selected source
germ, at ANY cutoff. In the double case enter the actual chosen positive
diagonal. In the ordinary case enter the unique true exterior at the
positive affine event, not the artificial zero-time origin. -/
theorem the_same_physical_positive_recut_of_an_attained_material_component_exhausts_every_nearby_original_section_point_on_its_own_label_inside_any_prescribed_neighbourhood_of_its_actual_source_angle
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {mk:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(marks:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) mk)
    {C:Type*}[TopologicalSpace C](i:C→H.originalPhysicalSeparatedDoubleSurface)(old:C→edgeOf R.sectionSet)
    (orig:∀m:C,H.OriginalSignedCutRayOrigin (mk (old m)).1 (mk (old m)).2 (i m).val)
    (diag:∀m:C,(old m).val.point∈H.HplusClosed∩H.HminusClosed→(i m).val=(old m).val)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)(reads:∀m,SameOriginalMaterialObserverLegReading H A h (i m))
    (w:C→ℝ)(d:ℝ)(dp:0<d):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
    let k:=fun m:X=>(A m).gaugedOutgoing (h m);let n:=fun m:X=>(A m).gaugedIncoming (h m)
    let phase:=originalCornerNormalPhase q k n;let F:=fun z:ℝ×ℝ×C=>H.actualExpBase (phase (i z.2.2) z.1 z.2.1)
    let J:=fun (r s:ℝ)(m:C)=>F (r*Real.exp (s+w m),r*Real.exp (-(s+w m)),m)
    let S₁:Set M:=(Subtype.val:H.outside→M) '' R.sectionSet
    (∀r∈Ioo 0 d,∀s:ℝ,∀m:C,J r s m∈H.outside)→(∀u v:ℝ,u*v=0→∀m:C,MaterialRoomAt F (u,v,m))→
    ∀a>0,∀(t:ℝ×C→ℝ)(g:ℝ×C→M),(∀z∈Ioo 0 a×ˢuniv,g z=J z.1 (t z) z.2)→
      (∀z∈Ioo 0 a×ˢuniv,∀s,J z.1 s z.2∈closure S₁↔s=t z)→
      ∀m:C,∀O∈𝓝 m,∀v>0,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 (old m).val,∀p:H.outside,k.point=p.val→p∈R.sectionSet→
        ∃r∈Ioo 0 a,r<v ∧ ∃y∈O,g (r,y)=p.val:=by
  classical
  intro X q k n phase F J S₁ outside rooms a ap t g graph unique m
  let z:=old m
  have axes(u v:ℝ)(y:C)(axisZero:u*v=0):F (u,v,y)∉H.outside:=
    no_point_of_either_signed_normal_axis_of_a_real_mark_can_be_an_interior_DOC_point (A (i y)) (i y).property (h (i y)) u v axisZero
  have finish(u v:ℝ)(up:0≤u)(vp:0≤v)(uv:u*v=0)(hit:F (u,v,m)=z.val.point)
      (ent:Tendsto (fun r:ℝ=>F (u+r,v+r,m)) (𝓝[>] 0) z.val.germ):
      ∀O∈𝓝 m,∀b>0,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 z.val,∀p:H.outside,k.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a,r<b ∧ ∃y∈O,g (r,y)=p.val:=
    a_genuine_signed_local_inverse_reads_each_positive_recut_within_any_prescribed_angular_window_at_its_original_physical_rim R F w z u v m up vp uv hit (rooms u v uv m) axes ent a ap t g graph unique
  by_cases pair:z.val.point∈H.HplusClosed∩H.HminusClosed
  · have same: (i m).val=z.val:=diag m pair
    have p0:F (0,0,m)=z.val.point:=by
      have at0:=congrArg Prod.fst (H.actualExpPhase_eq_of_true_flight (Flight.rest (H:=H) (q (i m)) (show (0:ℝ)≤1 by norm_num)))
      change H.actualExpBase (q (i m),(0:ℝ) • k (i m)+(0:ℝ) • n (i m))=z.val.point
      simp only [zero_smul,add_zero]
      exact at0.trans (congrArg OriginalExteriorSideGerm.point same)
    apply finish 0 0 le_rfl le_rfl (zero_mul _) p0
    rw [←show (i m).val.germ=z.val.germ from congrArg OriginalExteriorSideGerm.germ same]
    simpa only [zero_add,F] using material_positive_diagonal_enters_this_original_label (i m) A h (reads m)
  · have form:=H.actualS1_each_true_ordinary_label_is_full_exterior_germ (p:=z.val.point) (by
      have g:=(marks z).2.2.2 pair
      cases e:(mk z).1
      · rw [e] at g
        exact Or.inr ⟨H.horizonTimeReverse_future_horizon ▸ g.1.1,H.horizonTimeReverse_chronoFuture ▸ g.1.2⟩
      · rw [e] at g;exact Or.inl g.1) z.val rfl
    obtain ⟨b,bp,_,_,_,_,ev,_,_⟩:=
      an_ordinary_event_of_the_original_signed_section_reached_from_a_real_double_origin_is_on_the_positive_axis_of_every_registered_frame_with_its_actual_nonzero_transverse_affine_derivative R marks z pair (i m) (orig m) (A (i m)) (h (i m)) (hp (i m))
    cases eb:(mk z).1
    · have hit:F (0,b,m)=z.val.point:=by
        simpa only [F,phase,originalCornerNormalPhase,eb,Bool.false_eq_true,ite_false,zero_smul,zero_add] using ev
      exact finish 0 b le_rfl bp.le (zero_mul _) hit (material_positive_diagonal_off_an_ordinary_axis_enters_the_actual_DOC F w z.val form 0 b m le_rfl bp.le (zero_mul _) hit (rooms _ _ (zero_mul b) m) d dp outside)
    · have hit:F (b,0,m)=z.val.point:=by
        simpa only [F,phase,originalCornerNormalPhase,eb,ite_true,zero_smul,add_zero] using ev
      exact finish b 0 bp.le le_rfl (mul_zero _) hit (material_positive_diagonal_off_an_ordinary_axis_enters_the_actual_DOC F w z.val form b 0 m bp.le le_rfl (mul_zero _) hit (rooms _ _ (mul_zero b) m) d dp outside)

theorem the_same_physical_positive_recut_of_an_attained_material_component_exhausts_every_nearby_original_section_point_on_its_own_label
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {mk:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(marks:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) mk)
    {C:Type*}[TopologicalSpace C](i:C→H.originalPhysicalSeparatedDoubleSurface)(old:C→edgeOf R.sectionSet)
    (orig:∀m:C,H.OriginalSignedCutRayOrigin (mk (old m)).1 (mk (old m)).2 (i m).val)
    (diag:∀m:C,(old m).val.point∈H.HplusClosed∩H.HminusClosed→(i m).val=(old m).val)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)(reads:∀m,SameOriginalMaterialObserverLegReading H A h (i m))
    (w:C→ℝ)(d:ℝ)(dp:0<d):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
    let k:=fun m:X=>(A m).gaugedOutgoing (h m);let n:=fun m:X=>(A m).gaugedIncoming (h m)
    let phase:=originalCornerNormalPhase q k n;let F:=fun z:ℝ×ℝ×C=>H.actualExpBase (phase (i z.2.2) z.1 z.2.1)
    let J:=fun (r s:ℝ)(m:C)=>F (r*Real.exp (s+w m),r*Real.exp (-(s+w m)),m)
    let S₁:Set M:=(Subtype.val:H.outside→M) '' R.sectionSet
    (∀r∈Ioo 0 d,∀s:ℝ,∀m:C,J r s m∈H.outside)→(∀u v:ℝ,u*v=0→∀m:C,MaterialRoomAt F (u,v,m))→
    ∀a>0,∀(t:ℝ×C→ℝ)(g:ℝ×C→M),(∀z∈Ioo 0 a×ˢuniv,g z=J z.1 (t z) z.2)→
      (∀z∈Ioo 0 a×ˢuniv,∀s,J z.1 s z.2∈closure S₁↔s=t z)→
      ∀m:C,∀v>0,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 (old m).val,∀p:H.outside,k.point=p.val→p∈R.sectionSet→
        ∃r∈Ioo 0 a,r<v ∧ ∃y:C,g (r,y)=p.val :=by
  intro X q k n phase F J S₁ outside rooms a ap t g graph unique m b bp
  have near:=the_same_physical_positive_recut_of_an_attained_material_component_exhausts_every_nearby_original_section_point_on_its_own_label_inside_any_prescribed_neighbourhood_of_its_actual_source_angle
    R marks i old orig diag A h hp reads w d dp outside rooms a ap t g graph unique m univ univ_mem b bp
  filter_upwards [near] with k served
  intro p hit member
  obtain ⟨r,rr,rv,y,_,eq⟩:=served p hit member
  exact ⟨r,rr,rv,y,eq⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_physical_positive_recut_of_an_attained_material_component_exhausts_every_nearby_original_section_point_on_its_own_label_inside_any_prescribed_neighbourhood_of_its_actual_source_angle

#print axioms EMClassification.C30RSeatEnds.the_same_physical_positive_recut_of_an_attained_material_component_exhausts_every_nearby_original_section_point_on_its_own_label
