import TOD6_OTHER_END_ACTUAL_THE_NATIVE_LONGITUDINAL_KAPPA_ALONG_EVERY_CLOSED_RADIAL_FIRST_DISK_FOLLOWS_FROM_THE_PHYSICAL_SPEED_CURVATURE_AND_RADICAL_CLOCK
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_COVARIANT_EQUATION_OF_THE_ORIGINAL_INCOMING_SCREEN_FRAME_AND_ITS_FULL_LAUNCH_GERM_SURVIVE_THE_AFFINE_HORIZON_NORMALIZATION_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- The actual center-clock manifold derivative, not a separate written
Jacobi coefficient, supplies the first column in the radial kappa identity. -/
theorem other_end_actual_written_affine_radial_clock_at_any_radius_is_the_same_multiple_of_its_physical_parallel_null_vector
    (p:M) (o:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F:ℝ×ℝ→M) (K:(v:ℝ×ℝ)→TVec (F v)) (s r a:ℝ)
    (hSrc:F (s,r)∈(extChartAt STModel p).source)
    (hF:MDifferentiableAt RModel STModel (fun t:ℝ => F (t,r)) s)
    (hPhys:mfderiv RModel STModel (fun t:ℝ => F (t,r)) s (1:ℝ)=a • K (s,r))
    (hj:DifferentiableAt ℝ (fun v:ℝ×ℝ => L.symm ((extChartAt STModel p) (F v)-o)) (s,r)) :
    fderiv ℝ (fun v:ℝ×ℝ => L.symm ((extChartAt STModel p) (F v)-o)) (s,r) (1,0)=
      a • L.symm (chartForward p (F (s,r)) (K (s,r))) := by
  let e:=extChartAt STModel p
  let f:=fun t:ℝ => F (t,r)
  let j:=fun v:ℝ×ℝ => L.symm (e (F v)-o)
  have he:MDifferentiableAt STModel STModel e (f s):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using hSrc)
  have hW:DifferentiableAt ℝ (e ∘ f) s:=mdifferentiableAt_iff_differentiableAt.mp (he.comp s hF)
  let A:=fderiv ℝ (e ∘ f) s
  have h0:A (1:ℝ)=chartForward p (f s) (mfderiv RModel STModel f s (1:ℝ)):=by
    change fderiv ℝ (e ∘ f) s 1=_
    rw [← mfderiv_eq_fderiv,mfderiv_comp s he hF];rfl
  have h1:HasFDerivAt (fun t:ℝ => j (t,r)) (L.symm.toContinuousLinearMap.comp A) s:=
    L.symm.toContinuousLinearMap.hasFDerivAt.comp s (hW.hasFDerivAt.sub_const o)
  have hi:HasDerivAt (fun t:ℝ => (t,r)) (1,0) s:=(hasDerivAt_id s).prodMk (hasDerivAt_const s r)
  have hjf:HasFDerivAt j (fderiv ℝ j (s,r)) (s,r):=hj.hasFDerivAt
  have h2:HasDerivAt (fun t:ℝ => j (t,r)) (fderiv ℝ j (s,r) (1,0)) s:=by
    have h:=hjf.comp_hasDerivAt_of_eq s hi (show (fun t:ℝ => (t,r)) s=(s,r) from rfl)
    exact h
  have hEq:(L.symm.toContinuousLinearMap.comp A) (1:ℝ)=fderiv ℝ j (s,r) (1,0):=
    h1.hasDerivAt.unique h2
  change fderiv ℝ j (s,r) (1,0)=_
  calc
    _=L.symm (A 1):=hEq.symm
    _=L.symm (chartForward p (f s) (mfderiv RModel STModel f s (1:ℝ))):=congrArg L.symm h0
    _=L.symm (chartForward p (f s) (a • K (s,r))):=congrArg (fun w:SpaceTimeModel => L.symm (chartForward p (f s) w)) hPhys
    _=_:=by rw [(chartForward p (f s)).map_smul,L.symm.map_smul]

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_affine_radial_clock_at_any_radius_is_the_same_multiple_of_its_physical_parallel_null_vector
