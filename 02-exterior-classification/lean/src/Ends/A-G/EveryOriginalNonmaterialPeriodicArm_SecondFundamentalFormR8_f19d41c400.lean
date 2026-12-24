import C30RSeatEndsOnTheWholeRealPeriodicAxisTheAngularMetricOfTheActualGaussianTubeIsExactlyTheSamePhysicalScreenInItsOwnTimeIndependentLabelCoordinatesR3
import C30RSeatEndsTheTruePeriodicGaussianMetricAtEachMissingCornerArmHasItsOwnNormalizedSurfaceGravityCoefficientsAndPositiveScreenOnTheEntireSignedRoomR4
import C30RSeatEndsTheSamePhysicalSurfGravityOfTheActualPeriodicGaussianArmIsTheWholeZeroSheetsRadialLongitudinalDerivativeInEveryOverlappingAngularSourceR6
import C30RSeatEndsTheTwoAngularRowsOfThePhysicalMaxwellFieldAndItsActualLocalDualVanishOnEveryRealFiniteTimeZeroSheetOfThePeriodicGaussianArmR3
import C30RSeatEndsTheComplexMaxwellPairOfItsOwnTrueWrittenMetricOnTheActualPeriodicGaussianArmHasZeroExteriorDerivativeAndTheTwoCorrectPhysicalZeroScreenRows
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

def ActualMixedGaussianArmWithItsOwnEntireNativeElectrovacData
    {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(up:Bool)(C:Set (edgeOf R.sectionSet))
    (inv:∀s y,y∈C→P s y∈C)(T a:ℝ):Prop:=
    let Q:=if up then H else H.horizonTimeReverse
    ∃ch:ChartedSpace (ℝ×ℝ) C,letI:=ch
    ∃man:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C,letI:=man
    ∃(W:(p:M)→TVec p)(B:ℝ→C→ℝ×ℝ)(w:C→ℝ),
      let L:=fun y:C=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (W y.val.val.point))
      let κ:=Real.log a/T;let A:=fun y:C=>(B T y).1/(a-1)
      let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L u.2) (Real.exp (κ*u.1-w u.2)-A u.2)).1
      ∃N:(v:ℝ×C)→TVec (V v),let J:=fun (r:ℝ)(v:ℝ×C)=>Q.actualExpBase (V v,r • N v)
        (∀v,V v∈Q.Hplus) ∧ (∀t y,ActualRegularLogGaussianPrice H V J κ t y) ∧
        ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞
          (fun u:ℝ×C=>(⟨P (orientedStationaryTime up u.1) u.2.val,inv _ _ u.2.property⟩:C)) ∧
        (let move:=fun (s:ℝ)(y:C)=>(⟨P (orientedStationaryTime up s) y.val,inv _ _ y.property⟩:C)
         let K:=fun v:ℝ×C=>Real.exp (κ*v.1-w v.2)-A v.2
         let I:=𝓘(ℝ,ℝ×ℝ);let Z:=RModel.prod I;let D:=fun v=>mfderiv Z STModel V v
         ((∀v,K v∈H.originalCenteredAffineDomain (L v.2)) ∧
          (∀y:C,∃u:ℝ,0<u ∧ L y=phaseScale u (k y.val).2) ∧
          (∀y:C,move T y=y ∧ (B T y).2=a⁻¹) ∧
          (∀y:C,∀l:ℝ×ℝ,l≠0→0<H.actualOrdinarySectionForm (fun q:C=>q.val.val.point) y l l)) ∧
         (∀s y,ActualAffineRead H (L (move s y)) (H.stationaryPhase (orientedStationaryTime up s) (L y)) (B s y)) ∧
         ContMDiff Z STModel ∞ V ∧
         (∀v l r,Q.g (V v) (D v l) (D v r)=H.actualOrdinarySectionForm (fun q:C=>q.val.val.point) v.2 l.2 r.2) ∧
         (∀v,Q.g (V v) (D v (1,0)) (N v)=1 ∧ (∀l:ℝ×ℝ,Q.g (V v) (D v (0,l)) (N v)=0) ∧ Q.g (V v) (N v) (N v)=0) ∧
         ActuallyNormalizedPositiveAffineClock move B A w κ ∧
         ContMDiff I RModel ∞ (fun y:C=>(Real.log (A y)+w y)/κ) ∧
         (∀y:C,V ((Real.log (A y)+w y)/κ,y)=y.val.val.point) ∧
         (∀s v,H.stationaryPhase (orientedStationaryTime up s) (V v,N v)=
           (V (v.1+s,move s v.2),N (v.1+s,move s v.2)))) ∧
        (∀K₀:Set C,IsCompact K₀→∃ε>0,∀r∈Ioo (0:ℝ) ε,∀v:ℝ×C,v.2∈K₀→
          (∀s:ℝ,J r (v.1+s,⟨P (orientedStationaryTime up s) v.2.val,inv _ _ v.2.property⟩)=
            H.flow.eval (orientedStationaryTime up s) (J r v)) ∧
          ∃(y₀:C)(E E₀:H.actualOutsideOpen),y₀.val=P (orientedStationaryTime up (-v.1)) v.2.val ∧
            E.val=J r v ∧ E₀.val=J r (0,y₀) ∧ H.actualOrbitProjection E=H.actualOrbitProjection E₀) ∧
        ∀y:C,let e:=chartAt (ℝ×ℝ) y;let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
          ∃O:Set (ℝ×ℝ),IsOpen O ∧ e y∈O ∧ O⊆e.target ∧ ∃δ>0,OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T (orientedStationaryTime up T) δ O ∧
            (∀r∈Ioo (0:ℝ) δ,∀b∈O,∀t:ℝ,X (r,t,b)∈H.outside)

theorem the_same_actual_periodic_arm_at_a_missing_origin_itself_has_its_true_surface_gravity_and_Maxwell_pair_and_pays_the_full_null_second_form_before_applying_the_radial_induction
    {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    {R:OriginalC30RSignedDegreeSection H}{P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}{up:Bool}{C:Set (edgeOf R.sectionSet)}
    {inv:∀s y,y∈C→P s y∈C}{T a:ℝ}(tp:0<T)
    (arm:OriginalMixedArmOwnsItsActualGaussianHalf R P k up C inv T a):
    ActualMixedGaussianArmWithItsOwnEntireNativeElectrovacData R P k up C inv T a:=by
  classical
  unfold ActualMixedGaussianArmWithItsOwnEntireNativeElectrovacData
  intro Q
  let I:=𝓘(ℝ,ℝ×ℝ)
  obtain ⟨ch,man,W₀,B,w,ps,geometry,affine,clock,hSmooth,cutTrace,vsm,ord,gram,N,normal,moveN,rooms,_,material,wide⟩:=arm
  letI natCh:ChartedSpace (ℝ×ℝ) C:=ch
  letI natMan:IsManifold I ∞ C:=man
  let q₀:=fun y:C=>y.val.val.point
  let L:=fun y:C=>(q₀ y,horizonObserverNormalize (Q.g (q₀ y)) (k y.val).2.2 (W₀ (q₀ y)))
  let κ:=Real.log a/T;let A:=fun y:C=>(B T y).1/(a-1)
  let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L u.2) (Real.exp (κ*u.1-w u.2)-A u.2)).1
  let J:=fun (r:ℝ)(v:ℝ×C)=>Q.actualExpBase (V v,r • N v)
  let Γ:=fun (y:C)(u v:ℝ×ℝ)=>H.actualOrdinarySectionForm q₀ y u v
  have same:Q.g=H.g:=by cases up <;> rfl
  have sameF:Q.F=H.F:=by cases up <;> rfl
  have zeroJ(v:ℝ×C):J 0 v=V v:=by
    change Q.actualExpBase (V v,(0:ℝ) • N v)=V v;rw [zero_smul]
    have eq:=congrArg (fun q:M×SpaceTimeModel=>q.1) (Q.actualExpPhase_zero_launch (V v))
    exact eq
  have own(v)(u u':ℝ×(ℝ×ℝ)):H.g (V v) (mfderiv (RModel.prod I) STModel V v u) (mfderiv (RModel.prod I) STModel V v u')=Γ v.2 u.2 u'.2:=by
    rw [←same];exact gram v u u'
  have null(v)(u:ℝ×(ℝ×ℝ)):H.g (V v) (mfderiv (RModel.prod I) STModel V v (1,0)) (mfderiv (RModel.prod I) STModel V v u)=0:=by
    rw [own];change H.actualOrdinarySectionForm q₀ v.2 0 u.2=0;rw [map_zero];rfl
  have sameOrbit(K₀:Set C)(co:IsCompact K₀):∃ε>0,∀r∈Ioo (0:ℝ) ε,∀v:ℝ×C,v.2∈K₀→
      (∀s:ℝ,J r (v.1+s,⟨P (orientedStationaryTime up s) v.2.val,inv _ _ v.2.property⟩)=
            H.flow.eval (orientedStationaryTime up s) (J r v)) ∧
          ∃(y₀:C)(E E₀:H.actualOutsideOpen),y₀.val=P (orientedStationaryTime up (-v.1)) v.2.val ∧
        E.val=J r v ∧ E₀.val=J r (0,y₀) ∧ H.actualOrbitProjection E=H.actualOrbitProjection E₀:=by
    obtain ⟨D,_,sub,_,ε,ep,flight,hit⟩:=material K₀ co
    refine ⟨ε,ep,?_⟩
    intro r hr v hv
    obtain ⟨E,E₀,eq,at₀,project⟩:=hit r hr v (sub hv)
    have f:=flight r ⟨(neg_lt_zero.mpr ep).trans hr.1,hr.2⟩ v (sub hv)
    refine ⟨f.2,⟨P (orientedStationaryTime up (-v.1)) v.2.val,inv _ _ v.2.property⟩,E,E₀,rfl,eq,at₀,project⟩
  refine ⟨ch,man,W₀,B,w,N,ord,rooms,ps,⟨geometry,affine,vsm,gram,normal,clock,hSmooth,cutTrace,moveN⟩,sameOrbit,?_⟩
  intro y e X
  obtain ⟨A₀,oa,ay,atg,ε,ep,reals,enters⟩:=wide y
  obtain ⟨O,oo,oy,sub,δ,dp,de,pde,rad⟩:=the_actual_normal_column_of_one_true_signed_periodic_Gaussian_half_equals_the_original_clock_on_a_fixed_radial_and_angular_neighborhood_at_all_real_times H V J κ T _ tp rooms y A₀ oa ay atg ε ep reals
  let K:=actualSingleNullCollarRead;let E:=ℝ×(ℝ×(ℝ×ℝ));let Y:=X∘K
  let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
  let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
  let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0);let f₁:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
  let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2);let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
  let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
  let g00:=fun z=> -2*κ+axisRead 1 z*f₁ z
  let G:=gncActualRadialMetric g00 h₂ h₃ p q s;let Z:=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F
  have zo:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr dp,dp⟩
  have reg(r)(hr:r∈Ioo (-δ) δ)(b)(hb:b∈O)(t:ℝ):PhysicalRegularAt X (r,t,b):=
    (reals r ⟨(neg_le_neg de).trans_lt hr.1,hr.2.trans_le de⟩ b (sub hb) t).1
  have keepPDE:=pde
  obtain ⟨wo,seg,time,xs,gs,fs,sym,skewg,eq,per⟩:=keepPDE
  have base:=fun b (hb:b∈O) (t:ℝ)=>all_actual_tangential_writers_of_the_true_zero_radius_sheet_are_orthogonal_to_its_logarithmic_clock H V J zeroJ vsm null y (t,b) (atg (sub hb)) (reg 0 zo b hb t)
  have three:=the_actual_radially_convex_periodic_electrovac_source_has_its_own_three_physical_smooth_radial_metric_factors_and_the_true_axis_values H X T _ δ dp O oo pde reg rad base
  have slope:=every_point_of_the_actual_periodic_written_zero_sheet_has_radial_longitudinal_metric_slope_minus_twice_its_own_common_physical_surface_gravity H V J κ rooms y T _ δ O dp oo (sub.trans atg) pde reg
  have norm:=the_same_original_signed_Gaussian_room_has_its_actual_surface_gravity_normalization_and_strict_screen_positivity_without_postulating_an_auxiliary_angular_metric H Y T κ W wo seg (fun z hz=>time z hz T) three (fun z hz=>(eq z hz).1) slope
  have keepNorm:=norm
  obtain ⟨f₁c,h₂c,h₃c,repr,pos,coeff⟩:=keepNorm
  have axis(z)(hz:z∈W)(zr:axisRead 1 z=0):Y z∈Q.Hplus:=by
    change J (K z).1 ((K z).2.1,e.symm (K z).2.2)∈Q.Hplus
    rw [show (K z).1=0 from zr,zeroJ];exact ord _
  have nn(z)(hz:z∈W)(zr:axisRead 1 z=0):g z 0 0=0:=by
    have v:=congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B 0 0) (repr hz).symm
    change g z 0 0=axisRead 1 z*g00 z at v
    simpa only [zr,zero_mul] using v
  have rawFaraday:=the_actual_original_ordinary_logarithmic_zero_sheet_reads_zero_in_both_angular_slots_of_its_native_Faraday_field_and_its_physical_dual Q Y W wo (fun z hz=>(xs z hz).1.1) axis
  have mzero(z)(hz:z∈W)(zr:axisRead 1 z=0):F z 0 2=0 ∧ F z 0 3=0:=by
    have rr:=rawFaraday (by rw [same];exact nn) z hz zr
    change restMassActualNativeSpacetimeTensorPull Y H.F z 0 2=0 ∧ restMassActualNativeSpacetimeTensorPull Y H.F z 0 3=0
    rw [←sameF]
    exact ⟨(rr 2 (by decide)).1,(rr 3 (by decide)).1⟩
  have anti(z)(hz:z∈W)(i j:Ix4):F z j i= -F z i j:=congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i j) (skewg z)
  obtain ⟨field,zsk,zreg,zclosed,period,z0⟩:=the_two_original_electrovac_exterior_equations_and_the_actual_Faraday_null_rows_fill_every_Maxwell_input_for_the_same_physical_periodic_radial_induction W wo κ T f₁ h₂ h₃ p q s F g gs fs eq (fun z hz=>time z hz T) per anti (fun z hz=>(pos z hz).2) mzero repr
  have derivative:=a_material_screen_on_the_same_true_Gaussian_sheet_has_zero_longitudinal_derivatives_in_both_of_its_written_angular_slots H V J Γ zeroJ vsm own y T (orientedStationaryTime up T) δ O dp oo (sub.trans atg) gs (reg 0 zo)
  have full(z)(hz:z∈W)(zr:axisRead 1 z=0)(i j:Ix4)(hi:gncScreenSlot i)(hj:gncScreenSlot j):christoffel G z 1 i j=0:=by
    have di:=((h₂c z hz).contDiffAt (wo.mem_nhds hz)).differentiableAt (by decide)
    have dj:=((h₃c z hz).contDiffAt (wo.mem_nhds hz)).differentiableAt (by decide)
    have no(i:Ix4)(h:gncScreenSlot i):i≠1:=by rcases h with rfl|rfl <;> decide
    have price:=gnc_actual_sheet_angular_radial_connection_is_time_screen_derivative g00 h₂ h₃ p q s z zr di dj (ne_of_gt (pos z hz).2) i j hi hj
    have d:=norm_actual_chartPartial_congr_open_eqOn W wo (fun x=>G x i j) (fun x=>g x i j) (fun _ hx=>congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i j) (repr hx)) z hz 0
    change christoffel G z 1 i j= -chartPartial (fun x=>G x i j) z 0/2 at price
    rw [d,derivative z hz zr i j (no i hi) (no j hj)] at price
    simpa using price
  refine ⟨O,oo,oy,sub.trans atg,δ,dp,?_,fun r hr b hb t=>enters r ⟨hr.1,hr.2.trans_le de⟩ b (sub hb) t⟩
  refine ⟨pde,norm,fun z hz=>⟨(field z hz).2,zclosed z hz⟩,fun z hz zr=>⟨z0 z hz zr,full z hz zr⟩,?_⟩
  intro curl
  exact gnc_actual_original_Gaussian_EinsteinMaxwell_all_periodic_radial_orders W wo κ T tp f₁ h₂ h₃ p q s F Z f₁c h₂c h₃c (gs 2 2) (gs 2 3) (gs 3 3) rfl anti zsk (fun z hz=>(pos z hz).1) (fun z hz=>(pos z hz).2) time zreg zclosed (fun z hz=>(period z hz).2) z0 (fun z hz=>(period z hz).1) (fun z hz=>(field z hz).1) (fun z hz=>(field z hz).2.1) full curl

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_periodic_arm_at_a_missing_origin_itself_has_its_true_surface_gravity_and_Maxwell_pair_and_pays_the_full_null_second_form_before_applying_the_radial_induction
