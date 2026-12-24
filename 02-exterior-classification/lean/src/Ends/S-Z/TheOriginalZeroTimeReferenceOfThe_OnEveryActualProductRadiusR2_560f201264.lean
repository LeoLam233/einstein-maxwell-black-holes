import C30RSeatEndsTheActualPositiveAngularPeriodOfAWhollyAttainedCountedReferencePaysItsOwnConstantNonzeroPhysicalNormalRateAndASmoothFiniteTimeGaugeAtEveryOriginalMarkR4
import C30RSeatEndsAnySmoothlyNormalizedPositiveNormalFrameOfTheSameWhollyAttainedCountedEndRecoversTheLiteralOldMaterialPointAndItsUnchangedOriginalQuotientReferenceR2
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def actualWhollyAttainedNormalizedCornerEvent
 {H:ClassificationInput (M:=M) (S:=S)}(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (h w:H.originalPhysicalSeparatedDoubleSurface→ℝ)(m:H.originalPhysicalSeparatedDoubleSurface)(A V:ℝ):M:=
 H.actualExpBase (m.val.point,(A*Real.exp (-w m)) • (B m).gaugedOutgoing (h m)+(V*Real.exp (w m)) • (B m).gaugedIncoming (h m))

/-- In the smooth frame fixed by the actual return, the whole orbit of
each point of the *given* counted material reference is realized by the
balanced normal exponential.  At its own (angle-dependent) origin in
real time both normal entries equal that same original radius. The
recut is only a time shift; its moving angular map need not be inverted. -/
theorem the_same_original_wholly_attained_counted_reference_reads_its_exact_whole_normalized_physical_orbit_through_the_equal_normal_diagonal_without_rechoosing_the_radius_or_angular_action
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (x:SpaceModel)(xR:H.R<‖x‖)(c:edgeComponents R.sectionSet)
 (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)(emb:IsOpenEmbedding φ)
 (kc:IsCompact (range φ))(kn:IsConnected (range φ))
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c)(reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
 (T:ℝ)(tp:0<T)(period:∀y,D.P.eval T y=y):
 let X:=H.originalPhysicalSeparatedDoubleSurface;let I:=𝓘(ℝ,ℝ×ℝ)
 ∃ch:ChartedSpace (ℝ×ℝ) X,letI :ChartedSpace (ℝ×ℝ) X:=ch
 ∃(h w:X→ℝ)(κ:ℝ)(l:↥c.val→ℝ), let G:=actualWhollyAttainedNormalizedCornerEvent B h w
 IsManifold I ∞ X ∧ (∀m,0<h m) ∧ 0<κ ∧ (∀m∈range φ,ContMDiffAt I RModel ∞ w m) ∧
 ∀(r:↥(Ioo (0:ℝ) D.a))(y:↥c.val), ∃j:H.actualOutsideOpen,
 j.val=G (φ y) (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y))) ∧
 D.b (r,y)=H.actualOrbitProjection j ∧
 (∀s:ℝ, ∃z:H.actualOutsideOpen,
   z.val=G (φ (D.P.eval (s-l y/κ) y)) (r.val*Real.exp (κ*s)) (r.val*Real.exp (-(κ*s))) ∧
   z.val=H.flow.eval (s-l y/κ) j.val ∧ H.actualOrbitProjection z=D.b (r,y)) ∧
 (∀z:H.actualOutsideOpen,H.actualOrbitProjection z=D.b (r,y)→∃s:ℝ,
   z.val=G (φ (D.P.eval (s-l y/κ) y)) (r.val*Real.exp (κ*s)) (r.val*Real.exp (-(κ*s)))):=by
 classical
 intro X I
 obtain ⟨ch,h,a,man,hp,_,kp,sw,_,moving⟩:=the_same_wholly_attained_counted_angular_period_pays_a_positive_exact_all_time_physical_boost_and_a_smooth_gauge_on_its_original_material_angle R x xR c φ emb kc kn B D reg T tp period
 letI :ChartedSpace (ℝ×ℝ) X:=ch
 let κ:=Real.log a/T
 let w:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (theGenuineMarkedMiddleGain B h s m))/T
 let G:=actualWhollyAttainedNormalizedCornerEvent B h w
 obtain ⟨l,real⟩:=the_same_wholly_attained_counted_reference_is_the_actual_material_log_graph_in_any_reciprocally_rescaled_observer_frame_with_the_literal_original_event_and_projection R c φ B D reg h w hp
 refine ⟨ch,h,w,κ,l,man,hp,kp,sw,?_⟩
 intro r y
 obtain ⟨j,read,orb⟩:=real r y
 change j.val=G (φ y) (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y))) at read
 have nz:κ≠0:=ne_of_gt (show 0<κ from kp)
 have cut:κ*(l y/κ)=l y:=by rw [mul_comm κ,div_mul_cancel₀ _ nz]
 refine ⟨j,read,orb,?_,?_⟩
 case _ =>
  intro s
  let t:=s-l y/κ
  let z:H.actualOutsideOpen:=⟨H.flow.eval t j.val,H.outside_stationary t j.property⟩
  have ins:G (φ y) (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y)))∈H.outside:=read ▸ j.property
  have push:=moving t y (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y))) ins
  change H.flow.eval t (G (φ y) (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y))))=
     G (φ (D.P.eval t y)) (Real.exp (κ*t)*(r.val*Real.exp (l y))) (Real.exp (-(κ*t))*(r.val*Real.exp (-(l y)))) at push
  have scale:κ*t+l y=κ*s:=by dsimp only [t];rw [mul_sub,cut,sub_add_cancel]
  have p:Real.exp (κ*t)*(r.val*Real.exp (l y))=r.val*Real.exp (κ*s):=by rw [←scale,Real.exp_add];ring
  have negscale: -(κ*t)+ -(l y)= -(κ*s):=by linarith only [scale]
  have m:Real.exp (-(κ*t))*(r.val*Real.exp (-(l y)))=r.val*Real.exp (-(κ*s)):=by rw [←negscale,Real.exp_add];ring
  rw [p,m,←read] at push
  refine ⟨z,push,rfl,?_⟩
  exact (Quotient.sound (show (orbitSetoid H.flow H.outside).r j z from ⟨t,rfl⟩)).symm.trans orb.symm
 case _ =>
  intro z hz
  have related:(orbitSetoid H.flow H.outside).r j z:=Quotient.exact (orb.symm.trans hz.symm)
  obtain ⟨t,zt⟩:=related
  have inside:G (φ y) (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y)))∈H.outside:=read ▸ j.property
  have push:=moving t y (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y))) inside
  change H.flow.eval t (G (φ y) (r.val*Real.exp (l y)) (r.val*Real.exp (-(l y))))=
    G (φ (D.P.eval t y)) (Real.exp (κ*t)*(r.val*Real.exp (l y))) (Real.exp (-(κ*t))*(r.val*Real.exp (-(l y)))) at push
  refine ⟨t+l y/κ,?_⟩
  have scale:κ*(t+l y/κ)=κ*t+l y:=by rw [mul_add,cut]
  rw [←read,zt] at push
  rw [add_sub_cancel_right,scale,Real.exp_add,neg_add,Real.exp_add]
  rw [push];congr 1 <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_wholly_attained_counted_reference_reads_its_exact_whole_normalized_physical_orbit_through_the_equal_normal_diagonal_without_rechoosing_the_radius_or_angular_action
