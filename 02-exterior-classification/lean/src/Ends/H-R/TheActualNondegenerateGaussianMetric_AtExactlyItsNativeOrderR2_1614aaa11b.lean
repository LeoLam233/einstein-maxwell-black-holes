import C30RSeatEndsThePhysicalInverseRadialSlotOfANormalizedGaussianOrdinaryEndIsTwoKappaTimesItsOwnRadiusWithUniformQuadraticRemainderForEveryMaterialTimeAndNegativeGravityWouldMakeItTimelikeR3
open Set Filter Function Topology
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3 ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
open SpinClifford StationaryRicci ChartCovariance
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



/-- Columns of the true (ρdt,dρ,dy) dual frame (in the original v,r,y
reader), with v=t+log r/(2κ), r=κρ²/2. -/
def positiveGaussianCoframeWriters (κ ρ:ℝ):Matrix Ix4 Ix4 ℝ:=
 !![ρ⁻¹,(κ*ρ)⁻¹,0,0;0,κ*ρ,0,0;0,0,1,0;0,0,0,1]
def positiveGaussianCoframeFoot (κ p q s:ℝ):Matrix Ix4 Ix4 ℝ:=
 !![-κ^2,0,0,0;0,1,0,0;0,0,p,q;0,0,q,s]
def positiveGaussianCoframeOrder (i j:Ix4):ℕ:=
 if (i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2) then 1 else 2

private def positiveCoframeQuotient (κ l h k a b c:ℝ):Matrix Ix4 Ix4 ℝ:=
 !![κ^2/4*l,κ/4*l,κ/2*h,κ/2*k;κ/4*l,1/4*l,1/2*h,1/2*k;κ/2*h,1/2*h,κ/2*a,κ/2*b;κ/2*k,1/2*k,κ/2*b,κ/2*c]

private theorem exact_native_matrix (κ ρ l h k p q s a b c:ℝ)(kp:κ≠0)(rp:ρ≠0):
 let r:=κ*ρ^2/2
 let L:=positiveGaussianCoframeWriters κ ρ
 let g:=gncMetricMat (r*(-2*κ+r*l)) (r*h) (r*k) (p+r*a) (q+r*b) (s+r*c)
 ∀i j:Ix4,(L.transpose*g*L) i j-positiveGaussianCoframeFoot κ p q s i j=
 ρ^(positiveGaussianCoframeOrder i j)*positiveCoframeQuotient κ l h k a b c i j:=by
 intro r L g i j
 fin_cases i <;> fin_cases j <;> simp [r,L,g,positiveGaussianCoframeWriters,positiveGaussianCoframeOrder,positiveGaussianCoframeFoot,positiveCoframeQuotient,gncMetricMat,Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply] <;> field_simp [kp,rp] <;> ring

theorem the_genuine_positive_gravity_original_material_metric_has_all_its_scaled_coframe_errors_factored_by_their_own_radius_to_the_first_or_second_power_with_a_smooth_periodic_quotient
 (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ T σ δ:ℝ)(kp:0<κ)(O:Set (ℝ×ℝ))
 (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T σ δ O):
 let K:=actualSingleNullCollarRead
 let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
 let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
 ∃C:SpaceTimeModel→Matrix Ix4 Ix4 ℝ,
 (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>C z i j) W) ∧
 (∀z∈W,C (z+T • eAxis 0)=C z) ∧
 ∀z∈W,∀ρ:ℝ,0<ρ→axisRead 1 z=κ*ρ^2/2→
 let f:=g (gncActualRadialFoot z)
 let L:=positiveGaussianCoframeWriters κ ρ
 ∀i j:Ix4,(L.transpose*g z*L) i j-positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3) i j=
 ρ^(positiveGaussianCoframeOrder i j)*C z i j:=by
 intro K g W
 let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
 let l:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
 let h:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
 let k:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
 let P:=fun (i j:Ix4)=>gncActualNormalizedRadialQuotient (fun z=>g z i j)
 obtain ⟨tube,norm,_,_,_⟩:=field
 obtain ⟨wo,seg,time,_,gs,_,_,_,_,per⟩:=tube
 obtain ⟨ls,hs,ks,repr,_,lper⟩:=norm
 let C:=fun z=>positiveCoframeQuotient κ (l z) (h z) (k z) (P 2 2 z) (P 2 3 z) (P 3 3 z)
 have sm(i j:Ix4):ContDiffOn ℝ ∞ (P i j) W:=
   gnc_actual_normalized_radial_quotient_smooth_in_same_room _ W W wo wo (gs i j) seg
 have shift(i j:Ix4):∀z∈W,P i j (z+T • eAxis 0)=P i j z:=
   gnc_actual_same_radial_factor_is_periodic _ W wo (gs i j) T (fun z hz=>time z hz T)
    (fun z hz=>congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) (per z hz).1) seg
 refine ⟨C,?_,?_,?_⟩
 · intro i j
   fin_cases i <;> fin_cases j <;> first
   | exact contDiffOn_const.mul ls
   | exact contDiffOn_const.mul hs
   | exact contDiffOn_const.mul ks
   | exact contDiffOn_const.mul (sm 2 2)
   | exact contDiffOn_const.mul (sm 2 3)
   | exact contDiffOn_const.mul (sm 3 3)
 · intro z hz
   obtain ⟨el,eh,ek⟩:=lper z hz
   change l (z+T • eAxis 0)=l z at el
   change h (z+T • eAxis 0)=h z at eh
   change k (z+T • eAxis 0)=k z at ek
   dsimp only [C]
   rw [el,eh,ek,shift 2 2 z hz,shift 2 3 z hz,shift 3 3 z hz]
 · intro z hz ρ rp rad foot L
   let r:=κ*ρ^2/2
   have scr(i j:Ix4):g z i j=g (gncActualRadialFoot z) i j+r*P i j z:=by
     have eq:=gnc_actual_same_radial_segment_factorization (fun p=>g p i j) W wo ((gs i j).of_le (by simp)) z (seg z hz)
     change g z i j-g (gncActualRadialFoot z) i j=axisRead 1 z*P i j z at eq
     rw [rad] at eq
     exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
   have met :g z=gncMetricMat (r*(-2*κ+r*l z)) (r*h z) (r*k z)
       (foot 2 2+r*P 2 2 z) (foot 2 3+r*P 2 3 z) (foot 3 3+r*P 3 3 z):=by
     have m:g z=gncMetricMat (axisRead 1 z*(-2*κ+axisRead 1 z*l z)) (axisRead 1 z*h z) (axisRead 1 z*k z) (g z 2 2) (g z 2 3) (g z 3 3):=(repr hz).symm
     rw [rad,scr 2 2,scr 2 3,scr 3 3] at m
     exact m
   intro i j
   rw [met]
   exact exact_native_matrix κ ρ (l z) (h z) (k z) _ _ _ _ _ _ kp.ne' rp.ne' i j
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_positive_gravity_original_material_metric_has_all_its_scaled_coframe_errors_factored_by_their_own_radius_to_the_first_or_second_power_with_a_smooth_periodic_quotient
