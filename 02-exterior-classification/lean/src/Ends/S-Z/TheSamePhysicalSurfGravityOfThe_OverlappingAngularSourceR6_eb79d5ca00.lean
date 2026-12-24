import C30RSeatEndsTheActualPeriodicArmOfTheOriginalIncompleteEdgeHasOneSignedRoomOfAllTimesOnWhichItsPhysicalRadialMetricRowIsExactlyTheLogarithmicClockR6
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- A recharting of the material angle leaves its *actual* time curve
at each fixed radius unchanged. Thus the squared logarithmic clock is
a scalar at the shared event, even though the angular Jacobian may be
nontrivial. Only the curve is compared, never a fictitious continuation
of one observer's chart over a whole return. -/
theorem two_actual_angular_writers_of_the_same_material_time_curve_have_the_same_physical_time_column_and_its_same_squared_length
    (H:ClassificationInput (M:=M) (S:=S))(X Y:(ℝ×(ℝ×(ℝ×ℝ)))→M)(r t:ℝ)(b c:ℝ×ℝ)
    (curve:∀v:ℝ,X (r,v,b)=Y (r,v,c))
    (xs:ContMDiffAt 𝓘(ℝ,ℝ×(ℝ×(ℝ×ℝ))) STModel ∞ X (r,t,b))
    (ys:ContMDiffAt 𝓘(ℝ,ℝ×(ℝ×(ℝ×ℝ))) STModel ∞ Y (r,t,c)):
    PhysicalPullbackAt H.g X (r,t,b) (0,1,0) (0,1,0)=PhysicalPullbackAt H.g Y (r,t,c) (0,1,0) (0,1,0):=by
  let E:=ℝ×(ℝ×(ℝ×ℝ));let I:=𝓘(ℝ,E)
  let J:=fun (y:ℝ×ℝ)(v:ℝ)=>(r,v,y)
  let L:ℝ→L[ℝ]E:=(0:ℝ→L[ℝ]ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0:ℝ→L[ℝ](ℝ×ℝ)))
  have ld(y:ℝ×ℝ):HasFDerivAt (J y) L t:=(hasFDerivAt_const (𝕜:=ℝ) r t).prodMk ((hasFDerivAt_id (𝕜:=ℝ) t).prodMk (hasFDerivAt_const y t))
  have lhs:=mfderiv_comp_apply (I:=RModel) (I':=I) (I'':=STModel) t (xs.mdifferentiableAt (by decide)) (ld b).hasMFDerivAt.mdifferentiableAt (1:ℝ)
  have rhs:=mfderiv_comp_apply (I:=RModel) (I':=I) (I'':=STModel) t (ys.mdifferentiableAt (by decide)) (ld c).hasMFDerivAt.mdifferentiableAt (1:ℝ)
  have yb:X∘J b=Y∘J c:=funext curve
  have rd(y:ℝ×ℝ):mfderiv RModel I (J y) t=L:=(ld y).hasMFDerivAt.mfderiv
  rw [rd b,yb,rhs,rd c] at lhs
  have column:mfderiv I STModel Y (r,t,c) (0,1,0)=mfderiv I STModel X (r,t,b) (0,1,0):=lhs
  unfold PhysicalPullbackAt;rw [curve t,column];rfl

/-- Genuine κ at the center, now as a derivative of the physical
clock-square evaluated along the real signed transverse exponential.
This is independent of the writing spacetime chart. -/
theorem the_centered_local_surface_gravity_in_a_true_logarithmic_Gaussian_room_is_the_radial_derivative_of_its_own_physical_clock_squared
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ t:ℝ)(l:C)
    (price:ActualRegularLogGaussianPrice H V J κ t l):
    let e:=chartAt (ℝ×ℝ) l;let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
    HasDerivAt (fun r:ℝ=>PhysicalPullbackAt H.g X (r,t,e l) (0,1,0) (0,1,0)) (-2*κ) 0:=by
  intro e X
  let E:=ℝ×(ℝ×(ℝ×ℝ));let x:E:=(0,t,e l);let Z:=fun (r:ℝ)=>(r,t,e l)
  let p:=V (t,e.symm (e l));let j:=extChartAt STModel p ∘ X;let G:=coordTensor H.g p
  let v:E:=(0,1,0);let n:E:=(1,0)
  let sq:=fun z:E=>immersionMetric G j z v v
  obtain ⟨⟨A,U,uo,ux,_,_,rows⟩,_,slope⟩:=price
  have read(z:E)(hz:z∈U):PhysicalPullbackAt H.g X z v v=sq z:=
    original_tensor_in_one_written_ambient_room_equals_its_literal_physical_pullback_in_every_pair_of_source_vectors H.g p X z (rows z hz).2.1 (rows z hz).1 v v
  have js:ContDiffAt ℝ ∞ j x:=(rows x ux).2.2.1
  have coef:ContDiffAt ℝ ∞ sq x:=by
    have sm:ContDiffAt ℝ ∞ (chartB G∘j) x:=((actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds ((extChartAt STModel p).map_source (rows x ux).1))).comp x js
    have vec:ContDiffAt ℝ ∞ (fun z=>fderiv ℝ j z v) x:=(js.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact (sm.clm_apply vec).clm_apply vec
  have zd:HasDerivAt Z n 0:=(hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (t,e l))
  have sqD:HasFDerivAt sq (fderiv ℝ sq x) (Z 0):=(coef.differentiableAt (by decide)).hasFDerivAt
  have dr:HasDerivAt (fun r=>sq (Z r)) (-2*κ) 0:=by
    have raw:=HasFDerivAt.comp_hasDerivAt (l:=sq) (l':=fderiv ℝ sq x) (f:=Z) (f':=n) (0:ℝ) sqD zd
    rw [show fderiv ℝ sq x n= -2*κ from slope] at raw;exact raw
  refine dr.congr_of_eventuallyEq ?_
  filter_upwards [zd.continuousAt.preimage_mem_nhds (uo.mem_nhds ux)] with r hr
  exact read (Z r) hr

/-- Same original coefficient in the recurrence coordinates, including
every base point in the chosen angle patch, not only its center. Pointwise
comparison in arbitrary angular coordinates uses the *same* time curve
before taking the transverse derivative. -/
theorem every_point_of_the_actual_periodic_written_zero_sheet_has_radial_longitudinal_metric_slope_minus_twice_its_own_common_physical_surface_gravity
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ:ℝ)
    (rooms:∀t y,ActualRegularLogGaussianPrice H V J κ t y)
    (y:C):
    let e:=chartAt (ℝ×ℝ) y;let E:=ℝ×(ℝ×(ℝ×ℝ));let X:=fun z:E=>J z.1 (z.2.1,e.symm z.2.2)
    let K:=actualSingleNullCollarRead;let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
    ∀(T s δ:ℝ)(O:Set (ℝ×ℝ)),0<δ→IsOpen O→O⊆e.target→
    PhysicalPeriodicEinsteinMaxwellGaussianTube H X T s δ O→
    (∀r∈Ioo (-δ) δ,∀b∈O,∀t:ℝ,PhysicalRegularAt X (r,t,b))→
    let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
    ∀z∈W,axisRead 1 z=0→chartPartial (fun x=>g x 0 0) z 1= -2*κ:=by
  intro e E X K g T s δ O dp oo sub native regular W z hz zr
  let b:=(K z).2.2;let t:=(K z).2.1;let l:=e.symm b
  let e':=chartAt (ℝ×ℝ) l;let c:=e' l;let X':=fun a:E=>J a.1 (a.2.1,e'.symm a.2.2)
  have ec:e'.symm c=l:=e'.left_inv (mem_chart_source _ _)
  let q:=fun r:ℝ=>z+r • eAxis 1
  have qd:HasDerivAt q (eAxis 1) 0:=by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 1)).const_add z)
  have q0:q 0=z:=by simp [q]
  obtain ⟨wo,_,_,_,gc,_,_,_,_,_⟩:=native
  obtain ⟨axes,_,_,_⟩:=the_native_reading_of_velocity_radius_and_both_generator_labels_gives_a_genuine_radially_convex_open_room_for_the_same_gaussian_null_chart δ dp (univ×ˢO) (isOpen_univ.prod oo)
  have a₁:K (eAxis 1)=((1:ℝ),(0:ℝ×(ℝ×ℝ))):=by
    have h:actualSingleNullCollarRead (eAxis 1)=((1:ℝ),(0:ℝ),(0:ℝ),(0:ℝ)):=by simpa using axes (1:Ix4)
    exact h.trans rfl
  have a₀:K (eAxis 0)=((0:ℝ),(1:ℝ),(0:ℝ×ℝ)):=by
    have h:actualSingleNullCollarRead (eAxis 0)=((0:ℝ),(1:ℝ),(0:ℝ),(0:ℝ)):=by simpa using axes (0:Ix4)
    exact h.trans rfl
  have kq(r):K (q r)=(r,t,b):=by
    change K (z+r • eAxis 1)=_
    rw [map_add,map_smul,a₁]
    have h:(K z).1=0:=zr
    apply Prod.ext
    · change (K z).1+r*1=r;rw [h];ring
    · change (K z).2+r • (0:ℝ×(ℝ×ℝ))=(K z).2;simp
  have km:ContMDiff STModel 𝓘(ℝ,E) ∞ K:=contMDiff_iff_contDiff.mpr K.contDiff
  have row(r)(rr:r∈Ioo (-δ) δ):g (q r) 0 0=PhysicalPullbackAt H.g X (r,t,b) (0,1,0) (0,1,0):=by
    have xs:ContMDiffAt 𝓘(ℝ,E) STModel ∞ X (K (q r)):=by
      rw [kq];exact (regular r rr b hz.2.2 t).1
    have D:=mfderiv_comp (q r) (xs.mdifferentiableAt (by decide)) (km.mdifferentiable (by decide) (q r))
    rw [mfderiv_eq_fderiv,K.fderiv] at D
    change H.g (X (K (q r))) (mfderiv STModel STModel (X∘K) (q r) (eAxis 0)) (mfderiv STModel STModel (X∘K) (q r) (eAxis 0))=_
    rw [D];change PhysicalPullbackAt H.g X (K (q r)) (K (eAxis 0)) (K (eAxis 0))=_
    rw [a₀,kq]
  have center:=the_centered_local_surface_gravity_in_a_true_logarithmic_Gaussian_room_is_the_radial_derivative_of_its_own_physical_clock_squared H V J κ t l (rooms t l)
  obtain ⟨A,D,do',dx,_,_,dg⟩:=(rooms t l).1
  let j:=fun r:ℝ=>(r,t,c)
  have jc:Continuous j:=continuous_id.prodMk continuous_const
  have nb₁:=jc.continuousAt (x:=(0:ℝ)) |>.preimage_mem_nhds (do'.mem_nhds dx)
  have nb₂:Ioo (-δ) δ∈𝓝 (0:ℝ):=isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr dp,dp⟩
  have same:(fun r=>g (q r) 0 0)=ᶠ[𝓝 (0:ℝ)](fun r=>PhysicalPullbackAt H.g X' (r,t,c) (0,1,0) (0,1,0)):=by
    filter_upwards [nb₁,nb₂] with r hr r0
    refine (row r r0).trans (two_actual_angular_writers_of_the_same_material_time_curve_have_the_same_physical_time_column_and_its_same_squared_length H X X' r t b c ?_ (regular r r0 b hz.2.2 t).1 (dg (j r) hr).2.1)
    intro v;change J r (v,l)=J r (v,e'.symm c);rw [ec]
  have derivative:HasDerivAt (fun r=>g (q r) 0 0) (-2*κ) 0:=center.congr_of_eventuallyEq same
  have gdiff:DifferentiableAt ℝ (fun x=>g x 0 0) (q 0):=by
    rw [q0];exact (((gc 0 0) z hz).contDiffAt (wo.mem_nhds hz)).differentiableAt (by decide)
  have direct:=gdiff.hasFDerivAt.comp_hasDerivAt 0 qd
  change fderiv ℝ (fun x=>g x 0 0) z (eAxis 1)=_
  simpa only [q0] using direct.unique derivative

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_centered_local_surface_gravity_in_a_true_logarithmic_Gaussian_room_is_the_radial_derivative_of_its_own_physical_clock_squared
#print axioms EMClassification.C30RSeatEnds.every_point_of_the_actual_periodic_written_zero_sheet_has_radial_longitudinal_metric_slope_minus_twice_its_own_common_physical_surface_gravity
