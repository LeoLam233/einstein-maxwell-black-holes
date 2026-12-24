import C30RSeatEndsTheTrueDegenerateGaussianMetricAndItsOwnFaradayFieldHaveUniformLinearNearHorizonLimitsForAllTwelveNormalizedPhysicalComponentsAndEveryScaledWordAtAllMaterialTimesR4
import TOD4_DEGENERATE_END_ACTUAL_NH_SMOOTH_STATIONARY_FIELDS
import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_MAXWELL_DILATION_R3
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



/-- The limiting coefficients are the actual zero-time, zero-radius restrictions of the old fields. The two electric angular derivatives are not independent data. -/
theorem the_actual_degenerate_periodic_horizon_has_its_own_smooth_metric_Maxwell_data_and_the_original_closed_field_identifies_both_surviving_angular_electric_rows
 (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)
 (P a δ:ℝ)(dp:0<δ)(O:Set (ℝ×ℝ))
 (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X 0 P a δ O)
 (all:ActualNormalizedElectrovacGaussianJetsOnTheSameNativeAngle H X 0 δ O):
 let K:=actualSingleNullCollarRead;let Y:=X∘K
 let W:=K ⁻¹' (Ioo (-δ) δ ×ˢ((univ:Set ℝ)×ˢO))
 let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
 let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
 let ell:=gncActualNormalizedRadialQuotient (fun z=>f z+2*0)
 let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
 let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
 let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
 let R:=fun (i j:Ix4)(z:SpaceTimeModel)=>F z i j
 let X₂:=gncActualNormalizedRadialQuotient (R 0 2);let X₃:=gncActualNormalizedRadialQuotient (R 0 3)

 let L:=actualNHReferenceRadialScaleCL 0
 ∃A:ActualSmoothNHWrittenData W,
  A.ellV=ell∘ L ∧ A.h₁=h₂∘ L ∧ A.h₂=h₃∘ L ∧ A.a=p∘ L ∧ A.b=q∘ L ∧ A.c=s∘ L ∧
  A.ψ= -(R 0 1∘ L) ∧ A.ζ=R 2 3∘ L ∧
  (∀z∈W,X₂ (L z)= -chartPartial A.ψ z 2 ∧ X₃ (L z)= -chartPartial A.ψ z 3):=by
 intro K Y W g F f ell h₂ h₃ p q s R X₂ X₃ L
 obtain ⟨tube,norm,_,_,_⟩:=field
 obtain ⟨wo,_,_,_,gs,fs,_,alt,em,_⟩:=tube
 obtain ⟨ls,hs₂,hs₃,_,pos,_⟩:=norm
 obtain ⟨_,jets⟩:=all
 have kL(z:SpaceTimeModel):K (L z)=(0,0,(K z).2.2):=by
   ext <;> simp [K,L,actualSingleNullCollarRead,actualNHReferenceRadialScaleCL,axisRead,eAxis]
 have map:MapsTo L W W:=by
   intro z hz
   change K (L z)∈Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO)
   rw [kL];exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,hz.2.2⟩
 have sm {h:SpaceTimeModel→ℝ}(hs:ContDiffOn ℝ ∞ h W):ContDiffOn ℝ ∞ (h∘ L) W:=hs.comp L.contDiff.contDiffOn map
 have axis {h:SpaceTimeModel→ℝ}(hs:ContDiffOn ℝ ∞ h W)(z)(hz:z∈W)(i:Ix4):
    chartPartial (h∘ L) z i=actualNHReferenceRadialScaleWeight 0 i*chartPartial h (L z) i:=by
   have h' := (hs.contDiffAt (wo.mem_nhds (map hz))).differentiableAt (by simp)
   change fderiv ℝ (h∘ L) z (eAxis i)=_
   rw [(h'.hasFDerivAt.comp z L.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
   change fderiv ℝ h (L z) (actualNHReferenceRadialScaleCL 0 (eAxis i))=_
   rw [actualNH_physical_zero_time_reference_axes,map_smul];rfl
 have az {h:SpaceTimeModel→ℝ}(hs:ContDiffOn ℝ ∞ h W)(z)(hz:z∈W)(i:Ix4)
     (hi:i=0 ∨ i=1):chartPartial (h∘ L) z i=0:=by
   rw [axis hs z hz i];rcases hi with rfl|rfl <;> simp [actualNHReferenceRadialScaleWeight]
 let A:ActualSmoothNHWrittenData W:=⟨ell∘ L,h₂∘ L,h₃∘ L,p∘ L,q∘ L,s∘ L,-(R 0 1∘ L),R 2 3∘ L,
   sm ls,sm hs₂,sm hs₃,sm (gs 2 2),sm (gs 2 3),sm (gs 3 3),(sm (fs 0 1)).neg,sm (fs 2 3),
   fun z hz=>(pos _ (map hz)).2,
   fun z hz=>⟨az ls z hz 0 (Or.inl rfl),az hs₂ z hz 0 (Or.inl rfl),az hs₃ z hz 0 (Or.inl rfl),az (gs 2 2) z hz 0 (Or.inl rfl),az (gs 2 3) z hz 0 (Or.inl rfl),az (gs 3 3) z hz 0 (Or.inl rfl)⟩,
   fun z hz=>⟨az ls z hz 1 (Or.inr rfl),az hs₂ z hz 1 (Or.inr rfl),az hs₃ z hz 1 (Or.inr rfl),az (gs 2 2) z hz 1 (Or.inr rfl),az (gs 2 3) z hz 1 (Or.inr rfl),az (gs 3 3) z hz 1 (Or.inr rfl)⟩⟩
 refine ⟨A,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
 intro z hz
 have z0:axisRead 1 (L z)=0:=congrArg Prod.fst (kL z)
 let Z:=gncOriginalWrittenGNCComplexPair 0 ell h₂ h₃ p q s F
 have station(j:Fin 2):chartPartial (R 1 (gncOriginalScreenAxis j)) (L z) 0=0:=by
   have jet:gncActualComplexTimeFlatOrder W 1 (fun x=>Z x 1 (gncOriginalScreenAxis j)):=(jets 1).J j
   have flat:gncActualTimeFlatOrder W 1 (R 1 (gncOriginalScreenAxis j)):=by
     simpa only [Z,R,gncOriginalWrittenGNCComplexPair,complexPhysicalPair,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using jet.1
   exact flat.2 (L z) (map hz) z0 0 (by decide)
 have row(i:Ix4)(j:Fin 2)(ij:gncOriginalScreenAxis j=i)(two:i=2 ∨ i=3):
     gncActualNormalizedRadialQuotient (R 0 i) (L z)= -chartPartial A.ψ z i:=by
   have neg:(fun x=>F x i 0)=ᶠ[𝓝 (L z)](fun x=> -F x 0 i):=by
     filter_upwards [wo.mem_nhds (map hz)] with x h
     exact congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m 0 i) (alt x)
   have st:chartPartial (R 1 i) (L z) 0=0:=ij ▸ station j
   have cl:exteriorDerivative F (L z) 0 1 i=0:=((em _ (map hz)).2).2.1 0 1 i
   rw [gnc_actual_normalized_radial_quotient_at_its_own_sheet _ _ z0,
       actualNH_same_original_closed_F_fixes_first_angular_radial_word F (L z) i cl st neg]
   have hA:chartPartial A.ψ z i= -chartPartial (R 0 1∘ L) z i:=by
     change fderiv ℝ (-(R 0 1∘ L)) z (eAxis i)=_
     rw [fderiv_neg];rfl
   rw [hA,neg_neg,axis (fs 0 1) z hz i]
   have hw:actualNHReferenceRadialScaleWeight 0 i=1:=by rcases two with rfl|rfl <;> rfl
   rw [hw,one_mul]
 exact ⟨row 2 0 rfl (Or.inl rfl),row 3 1 rfl (Or.inr rfl)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_degenerate_periodic_horizon_has_its_own_smooth_metric_Maxwell_data_and_the_original_closed_field_identifies_both_surviving_angular_electric_rows
