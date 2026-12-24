import C30RSeatEndsTheConnectedPhysicalSideOfAnActualSeparatedLabelCannotCrossTheTwoRealNullAxesAndEveryNearbyInteriorLabelReadsTheSamePositiveQuadrantR2
import C30RSeatEndsNoRealNullFlightFromTheBifurcationSurfaceCanMeetThePhysicalExteriorOnEitherSignedAxisOfTheOriginalMaterialExponentialR3
import C30RSeatEndsTheActualObserverNormalizedNormalExponentialOfOneCompactMaterialCornerBodyHasAUniformSignedSquareOfPhysicalFourDimensionalLocalInversesR3
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem positive_normal_pair_is_its_true_radius_and_balanced_log {C:Type*}
    (w:C→ℝ)(u v:ℝ)(m:C)(up:0<u)(vp:0<v):
    let r:=Real.sqrt (u*v);let k:=Real.log (u/r)-w m
    (r*Real.exp (k+w m),r*Real.exp (-(k+w m)),m)=(u,v,m):=by
  intro r k
  have rp:0<r:=Real.sqrt_pos_of_pos (mul_pos up vp)
  have square:r^2=u*v:=Real.sq_sqrt (mul_nonneg up.le vp.le)
  have e:Real.exp (k+w m)=u/r:=by dsimp only [k];rw [sub_add_cancel,Real.exp_log (div_pos up rp)]
  rw [Real.exp_neg,e]
  apply Prod.ext
  · change r*(u/r)=u;field_simp [rp.ne']
  · refine Prod.ext ?_ (by rfl)
    change r*(u/r)⁻¹=v
    rw [inv_div]
    field_simp [up.ne'] <;> nlinarith [square]

/-- Local source exhaustion on a *labelled* side. The genuine signed Exp
has a local physical inverse at the actual old event, possibly at a
nonzero point of an axis. Connectedness of this selected DOC side and a
single observed positive ray force the two true inverse coordinates to
be positive. Now the radius and the height are read from the actual
event and uniqueness on its log line identifies the actual cut. -/
theorem a_genuine_signed_local_inverse_reads_each_positive_recut_within_any_prescribed_angular_window_at_its_original_physical_rim
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {C:Type*}[TopologicalSpace C](F:ℝ×ℝ×C→M)(w:C→ℝ)(l:edgeOf R.sectionSet)
    (u₀ v₀:ℝ)(m₀:C)(hp:0≤u₀)(hm:0≤v₀)(onAxis:u₀*v₀=0)
    (atmark:F (u₀,v₀,m₀)=l.val.point)(room:MaterialRoomAt F (u₀,v₀,m₀))
    (noDOC:∀u v m,u*v=0→F (u,v,m)∉H.outside)
    (entered:Tendsto (fun r:ℝ=>F (u₀+r,v₀+r,m₀)) (𝓝[>] 0) l.val.germ)
    (a:ℝ)(ap:0<a)(t:ℝ×C→ℝ)(g:ℝ×C→M):
    let S₁:Set M:=(Subtype.val:H.outside→M) '' R.sectionSet
    let J:=fun (r k:ℝ)(m:C)=>F (r*Real.exp (k+w m),r*Real.exp (-(k+w m)),m)
    (∀z∈Ioo 0 a ×ˢ univ,g z=J z.1 (t z) z.2)→
    (∀z∈Ioo 0 a ×ˢ univ,∀k,J z.1 k z.2∈closure S₁↔k=t z)→
    ∀O∈𝓝 m₀,∀s>0,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 l.val,∀p:H.outside,k.point=p.val→p∈R.sectionSet→
      ∃r∈Ioo 0 a,r<s ∧ ∃y∈O,g (r,y)=p.val:=by
  classical
  intro S₁ J graph one O Om s sp
  let z₀:ℝ×ℝ×C:=(u₀,v₀,m₀)
  obtain ⟨E,src,reads⟩:=room
  have eq:E z₀=l.val.point:=reads.self_of_nhds.symm.trans atmark
  have target:l.val.point∈E.target:=eq ▸ E.map_source src
  have back:E.symm l.val.point=z₀:=by rw [←eq,E.left_inv src]
  let κ:=fun p:M=>(E.symm p).1;let eta₂:=fun p:M=>(E.symm p).2.1
  let ι:=fun p:M=>(E.symm p).2.2
  let ρ:=fun p:M=>Real.sqrt (κ p*eta₂ p)
  have ec:Tendsto E.symm (𝓝 l.val.point) (𝓝 z₀):=back ▸ (E.symm.continuousAt target).tendsto
  have continuousHere:∀ᶠ p in 𝓝 l.val.point,ContinuousAt κ p ∧ ContinuousAt eta₂ p:=by
    filter_upwards [E.open_target.mem_nhds target] with p ok
    exact ⟨continuous_fst.continuousAt.comp (E.symm.continuousAt ok),(continuous_fst.comp continuous_snd).continuousAt.comp (E.symm.continuousAt ok)⟩
  have events:∀ᶠ p in 𝓝 l.val.point,F (E.symm p)=p:=by
    filter_upwards [E.open_target.mem_nhds target,ec.eventually reads] with p ht hp'
    exact hp'.trans (E.right_inv ht)
  have never:∀ᶠ p in 𝓝 l.val.point,p∈H.outside→κ p*eta₂ p≠0:=by
    filter_upwards [events] with p pe
    intro doc uv
    exact noDOC (κ p) (eta₂ p) (ι p) uv (pe.symm ▸ doc)
  let srcRay:=fun r:ℝ=>(u₀+r,v₀+r,m₀)
  have rc:Continuous srcRay:=(continuous_const.add continuous_id).prodMk ((continuous_const.add continuous_id).prodMk continuous_const)
  have at0:srcRay 0=z₀:=by simp only [srcRay,z₀,add_zero]
  have sr:Tendsto srcRay (𝓝[>] (0:ℝ)) (𝓝 z₀):=at0 ▸ (rc.tendsto 0).mono_left nhdsWithin_le_nhds
  have seen:∃ᶠ p in l.val.germ,0<κ p ∧ 0<eta₂ p:=by
    intro bad
    have yes:∀ᶠ r in 𝓝[>] (0:ℝ),0<κ (F (srcRay r)) ∧ 0<eta₂ (F (srcRay r)):=by
      filter_upwards [sr.eventually (E.open_source.mem_nhds src),sr.eventually reads,self_mem_nhdsWithin] with r er rr rp
      have written:E.symm (F (srcRay r))=srcRay r:=by rw [rr,E.left_inv er]
      change 0<(E.symm (F (srcRay r))).1 ∧ 0<(E.symm (F (srcRay r))).2.1
      rw [written]
      exact ⟨add_pos_of_nonneg_of_pos hp rp,add_pos_of_nonneg_of_pos hm rp⟩
    obtain ⟨r,negative,positive⟩:=((entered.eventually bad).and yes).exists
    exact negative positive
  have side:=the_two_original_continuous_inverse_coordinates_are_both_positive_on_the_entire_chosen_exterior_germ_if_the_real_axes_miss_the_DOC_and_one_positive_ray_enters_that_label l.val κ eta₂ (continuousHere.mono (fun _ h=>h.1)) (continuousHere.mono (fun _ h=>h.2)) never seen
  have r0:ρ l.val.point=0:=by
    change Real.sqrt ((E.symm l.val.point).1*(E.symm l.val.point).2.1)=0
    rw [back];change Real.sqrt (u₀*v₀)=0;rw [onAxis,Real.sqrt_zero]
  have rd:ContinuousAt ρ l.val.point:=Real.continuous_sqrt.continuousAt.comp (continuousHere.self_of_nhds.1.mul continuousHere.self_of_nhds.2)
  have lim:Tendsto ρ (𝓝 l.val.point) (𝓝 0):=r0 ▸ rd.tendsto
  have pk:Tendsto (OriginalExteriorSideGerm.point:ActualS1OriginalLabel H→M) (𝓝 l.val) (𝓝 l.val.point):=OriginalExteriorSideGerm.point_continuous.continuousAt
  have angle:Tendsto ι (𝓝 l.val.point) (𝓝 m₀):=
    ((continuous_snd.comp continuous_snd).tendsto z₀).comp ec
  filter_upwards [side,pk.eventually (angle.eventually Om),pk.eventually events,pk.eventually (lim.eventually (Iio_mem_nhds ap)),pk.eventually (lim.eventually (Iio_mem_nhds sp))] with d cut inO dval da ds
  intro p dp pin
  have doc:d.point∈H.outside:=dp.symm ▸ p.property
  obtain ⟨plus,minus⟩:=cut doc
  let c:=ι d.point;let r:=ρ d.point;let k:=Real.log (κ d.point/r)-w c
  have pos:0<r:=Real.sqrt_pos_of_pos (mul_pos plus minus)
  have truePhase:J r k c=d.point:=(congrArg F (positive_normal_pair_is_its_true_radius_and_balanced_log w (κ d.point) (eta₂ d.point) c plus minus)).trans dval
  have pr:d.point∈closure S₁:=subset_closure ⟨p,pin,dp.symm⟩
  have rr:(r,c)∈Ioo 0 a ×ˢ univ:=⟨⟨pos,da⟩,mem_univ _⟩
  have hh:k=t (r,c):=(one (r,c) rr k).mp (truePhase.symm ▸ pr)
  exact ⟨r,⟨pos,da⟩,ds,c,inO,(graph (r,c) rr).trans ((congrArg (fun b=>J r b c) hh).symm.trans (truePhase.trans dp))⟩
theorem a_genuine_signed_local_inverse_and_one_true_ray_inside_the_separated_side_recover_every_nearby_original_section_point_at_its_exact_small_product_radius
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {C:Type*}[TopologicalSpace C](F:ℝ×ℝ×C→M)(w:C→ℝ)(l:edgeOf R.sectionSet)
    (u₀ v₀:ℝ)(m₀:C)(hp:0≤u₀)(hm:0≤v₀)(onAxis:u₀*v₀=0)
    (atmark:F (u₀,v₀,m₀)=l.val.point)(room:MaterialRoomAt F (u₀,v₀,m₀))
    (noDOC:∀u v m,u*v=0→F (u,v,m)∉H.outside)
    (entered:Tendsto (fun r:ℝ=>F (u₀+r,v₀+r,m₀)) (𝓝[>] 0) l.val.germ)
    (a:ℝ)(ap:0<a)(t:ℝ×C→ℝ)(g:ℝ×C→M):
    let S₁:Set M:=(Subtype.val:H.outside→M) '' R.sectionSet
    let J:=fun (r k:ℝ)(m:C)=>F (r*Real.exp (k+w m),r*Real.exp (-(k+w m)),m)
    (∀z∈Ioo 0 a ×ˢ univ,g z=J z.1 (t z) z.2)→
    (∀z∈Ioo 0 a ×ˢ univ,∀k,J z.1 k z.2∈closure S₁↔k=t z)→
    ∀s>0,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 l.val,∀p:H.outside,k.point=p.val→p∈R.sectionSet→
      ∃r∈Ioo 0 a,r<s ∧ ∃y:C,g (r,y)=p.val :=by
  intro S₁ J graph one s sp
  have near:=a_genuine_signed_local_inverse_reads_each_positive_recut_within_any_prescribed_angular_window_at_its_original_physical_rim
    R F w l u₀ v₀ m₀ hp hm onAxis atmark room noDOC entered a ap t g graph one univ univ_mem s sp
  filter_upwards [near] with k yes
  intro p pp member
  obtain ⟨r,rr,rs,m,_,eq⟩:=yes p pp member
  exact ⟨r,rr,rs,m,eq⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_signed_local_inverse_reads_each_positive_recut_within_any_prescribed_angular_window_at_its_original_physical_rim

#print axioms EMClassification.C30RSeatEnds.a_genuine_signed_local_inverse_and_one_true_ray_inside_the_separated_side_recover_every_nearby_original_section_point_at_its_exact_small_product_radius
