import C30RTod6RegularPhysicalAxes
import C30RSeatEndsTheSamePhysicalOrdinaryAndBothMixedNondegenerateHorizonMarksHaveOneHonestCommonLorentzianDoubleNormalExtensionForTheEntireDeformationAndAllOriginalSpacetimeJetsR5

namespace EMClassification.C30RSeatEnds
open Matrix Tod4 Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
private theorem c30r_read_dual (K:Mat) (v:E) (w:Ix4→ℝ) :
 chartB (fun _=>K) 0 v (WithLp.toLp 2 w : E) = ∑ i:Ix4,v i * (K *ᵥ w) i := by
 rw [chartB_eval]
 apply Finset.sum_congr rfl
 intro i _
 simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 change K i j*(v i*w j)=v i*(K i j*w j)
 ring
private theorem c30r_signed_sym (K:Mat) (hs:K.transpose=K) (v w:E) :
 chartB (fun _=>K) 0 v w=chartB (fun _=>K) 0 w v:=by
 rw [chartB_eval,chartB_eval,Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 have hij := congrArg (fun (D:Mat)=>D i j) hs
 change K j i=K i j at hij
 rw [hij]
 ring
/-- The claimed temporal covector is the *literal* dX⁰=(dA−dB)/2 on the same room.
Strict positivity of the whole spatial hyperplane, not merely the axis matrix, pays this. -/
theorem c30rTod6_inverse_regular_time_of_same_signed_inertia
 (K:Mat)(hs:K.transpose=K)(h:originalFiniteFaceLorentzInertia K):
 let c:=originalCanonicalSharpLogCovector (1/2) (1/2)
 c ⬝ᵥ (K⁻¹ *ᵥ c)<0:=by
 classical
 intro c
 let B:=chartB (fun _=>K) (0:E)
 let τ:E:=eAxis 0-eAxis 1
 let w:=K⁻¹ *ᵥ c
 let u:E:=WithLp.toLp 2 w
 let t:ℝ:=(u 0-u 1)/2
 have kw : K *ᵥ w=c:=by
   change K *ᵥ (K⁻¹ *ᵥ c)=c
   rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr h.1.ne),Matrix.one_mulVec]
 have read(v:E): B v u=(v 0-v 1)/2:=by
   change chartB (fun _=>K) 0 v (WithLp.toLp 2 w:E)=_
   rw [c30r_read_dual,kw]
   simp [c,originalCanonicalSharpLogCovector,Fin.sum_univ_four]
   <;> ring
 have dτ:(τ 0-τ 1)/2=(1:ℝ):=by norm_num [τ,eAxis]
 have ut:B τ u=1:=(read τ).trans dτ
 have tu:B u τ=1:=(c30r_signed_sym K hs u τ).trans ut
 have uu:B u u=t:=read u
 have sq:c ⬝ᵥ w=t:=by
   simp [c,originalCanonicalSharpLogCovector,dotProduct,Fin.sum_univ_four,t,u]
   <;> ring
 change c ⬝ᵥ w<0
 rw [sq]
 have un:u≠0:=by
   intro eq
   have hh:=ut
   rw [eq] at hh
   simpa using hh
 have hp(v:E)(ne:v≠0)(plane:v 0=v 1):0<B v v:=h.2.2 v ne plane
 have tne:t≠0:=by
   intro tz
   have ep:u 0=u 1:=by dsimp only [t] at tz;linarith
   linarith only [hp u un ep,uu,tz]
 by_contra hn
 have ht:0<t:=lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm tne)
 let v:E:=t • τ-u
 have plane:v 0=v 1:=by
   change t*τ 0-u 0=t*τ 1-u 1
   dsimp only [t]
   have a:τ 0=1:=by norm_num [τ,eAxis]
   have b:τ 1=(-1:ℝ):=by norm_num [τ,eAxis]
   rw [a,b];ring
 have nn:0≤B v v:=by
   by_cases z:v=0
   · simp [z]
   · exact (hp v z plane).le
 have ex:B v v=t^2*B τ τ-t:=by
   dsimp only [v]
   simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
     smul_eq_mul,ut,tu,uu]
   ring
 have nτ:B τ τ<0:=h.2.1
 nlinarith only [nn,ex,mul_neg_of_pos_of_neg (sq_pos_of_pos ht) nτ,ht]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_inverse_regular_time_of_same_signed_inertia

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic ClassificationInput
open scoped BigOperators Matrix ContDiff Manifold
open WedgeEdge
noncomputable section
set_option autoImplicit false
local notation "Ω" => ℝ × ℝ
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- Literal norm factor of the same deformed physical field in W, keeping both charges and twist. -/
def c30rTod6ActualAxisScale (s:ℝ)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)(electric magnetic twist:ℝ):ℝ:=
 let l:=(1-s)/(1+s)
 let f:= -γ Y Y
 let q:=1-l*f
 let u:=(1-f+electric^2+magnetic^2)/2
 let D:=(u+s*(1-u))^2+((s-1)*twist/2)^2
 (D/q)^(-(2/3):ℝ)*D

def c30rTod6PhysicalAxisReceipt (K:Mat)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)(l L:ℝ):Prop:=
 0<L ∧ c30rTod6RegularRead K=c30rTod6DiagonalScreen L (L • c30rTod5NativeSharpEndScreen γ Y l) ∧
 c30rTod6RegularTime ⬝ᵥ (K⁻¹ *ᵥ c30rTod6RegularTime)= -(1/L)

private theorem c30rTod6PhysicalAxis_of_polarization
 (K:Mat)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)
 (sym:∀u v,γ u v=γ v u)(pos:∀u,u≠0→0<γ u u)
 (l L:ℝ)(hl:0≤l)(hlp:0<L)
 (read:∀j k:Ix4,K j k=L*((eAxis j 0*eAxis k 1+eAxis j 1*eAxis k 0)/2+
   (γ (physicalSharpArmAxis (eAxis j)) (physicalSharpArmAxis (eAxis k))-
    (l*(2-l*(-γ Y Y))/(1-l*(-γ Y Y))^2)*
       γ Y (physicalSharpArmAxis (eAxis j))*γ Y (physicalSharpArmAxis (eAxis k))))):
 c30rTod6PhysicalAxisReceipt K γ Y l L:=by
 have zL (w:Ω):γ ((0,0):Ω) w=0:=by change γ 0 w=0; simp
 have zR (w:Ω):γ w ((0,0):Ω)=0:=by change γ w 0=0; simp
 have eq:K=originalCanonicalSharpNullScreenMatrix (L/2) (L • c30rTod5NativeSharpEndScreen γ Y l):=by
   ext j k
   rw [read]
   fin_cases j <;> fin_cases k <;>
     simp [originalCanonicalSharpNullScreenMatrix,physicalSharpArmAxis,eAxis,c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,
       ContinuousLinearMap.smulRight_apply,zL,zR] <;> ring_nf <;> simp_all
 rw [eq]
 exact ⟨hlp,c30rTod6_regular_axis_block_and_raised_time γ Y sym pos l L hl hlp⟩

theorem c30rTod6_actual_mixed_regular_axis_coefficients
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y:Ω×C→M}{κ:ℝ}{i:C}(A:OriginalCountedPhysicalRindlerPatch H Y κ i)(B:OriginalCountedSignedSharpRindlerRoom Qe adm A):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ i)
 let v:=physicalSharpArmAxis (B.vel x)
 ∀s∈Icc (0:ℝ) 1, c30rTod6PhysicalAxisReceipt (B.g s x) γ v ((1-s)/(1+s))
  (c30rTod6ActualAxisScale s γ v (B.electric x) (B.magnetic x) (B.twist x)):=by
 intro x γ v s hs
 let l:=(1-s)/(1+s)
 have lm:0≤l:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 have old:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H Y κ A
 obtain ⟨_,_,lp,read⟩:=B.exact_zero s hs
 exact c30rTod6PhysicalAxis_of_polarization (B.g s x) γ v (old.2.1 i A.center) old.2.2 l _ lm lp read

theorem c30rTod6_actual_ordinary_regular_axis_coefficients
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}{i:C}(A:ActualNativeGaussianFermiWriter H J κ T i)(B:OriginalCountedSignedSharpOrdinaryRoom Qe adm A):
 let x:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G ((chartAt Ω i) i)
 let v:=physicalSharpArmAxis (B.vel x)
 ∀s∈Icc (0:ℝ) 1, c30rTod6PhysicalAxisReceipt (B.g s x) γ v ((1-s)/(1+s))
  (c30rTod6ActualAxisScale s γ v (B.electric x) (B.magnetic x) (B.twist x)):=by
 intro x γ v s hs
 let l:=(1-s)/(1+s)
 have lm:0≤l:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 obtain ⟨_,_,_,_,_,_,sym⟩:=A.form
 have sy(a b:Ω):γ a b=γ b a:=by
   change chartB A.G x (c30rTod5LiftArmScreen a) (c30rTod5LiftArmScreen b)=chartB A.G x (c30rTod5LiftArmScreen b) (c30rTod5LiftArmScreen a)
   rw [chartB_eval,chartB_eval,Finset.sum_comm]
   congr 1;funext j;apply Finset.sum_congr rfl;intro k _
   rw [sym x k j,mul_comm ((c30rTod5LiftArmScreen a) k) ((c30rTod5LiftArmScreen b) j)]
 have po:=(c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A).1
 obtain ⟨_,_,lp,read⟩:=B.exact_zero s hs
 exact c30rTod6PhysicalAxis_of_polarization (B.g s x) γ v sy po l _ lm lp read
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_actual_ordinary_regular_axis_coefficients
#print axioms EMClassification.C30RSeatEnds.c30rTod6_actual_mixed_regular_axis_coefficients

namespace EMClassification.C30RSeatEnds
open Matrix Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem c30rTod6_ordinary_same_physical_regular_timelike_room
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀i:↥c.val,∃A:ActualNativeGaussianFermiWriter H J κ T i,∃W:OriginalCountedSignedSharpOrdinaryRoom Qe adm A,
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀s∈Icc (0:ℝ) 1,let h:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G ((chartAt Ω i) i)
 let v:=physicalSharpArmAxis (W.vel p)
 c30rTod6PhysicalAxisReceipt (h p) γ v ((1-s)/(1+s))
   (c30rTod6ActualAxisScale s γ v (W.electric p) (W.magnetic p) (W.twist p)) ∧
 (∀z∈U,chartB (fun _=>h z) 0 (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)<0 ∧
    c30rTod6RegularTime ⬝ᵥ ((h z)⁻¹ *ᵥ c30rTod6RegularTime)<0) ∧
 actualGraphFaceMetricPull h=h ∧
 (∀z∈U,0<z 0→0<z 1→h z=restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s) z):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro K J i
 obtain ⟨A,W,U,pu,sub,rev,field,_⟩:=every_genuine_positive_gravity_ordinary_mark_admits_one_smooth_Lorentzian_opposite_reflection_on_a_common_open_physical_parameter_room_with_all_normal_and_angular_words_uniformly_flat adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 refine ⟨A,W,U,pu,sub,rev,?_⟩
 intro s hs h γ v
 obtain ⟨_,sym,maps,inertia,closed,phys,_⟩:=field s hs
 have za:p 0=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 have zb:p 1=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 have hx:h p=W.g s p:=closed p pu (by rw [za]) (by rw [zb])
 refine ⟨?_,?_,maps,phys⟩
 · rw [hx]
   exact c30rTod6_actual_ordinary_regular_axis_coefficients Qe adm A W s hs
 · intro z hz
   exact ⟨(inertia z hz).2.1, c30rTod6_inverse_regular_time_of_same_signed_inertia (h z) (sym z) (inertia z hz)⟩

theorem c30rTod6_mixed_same_physical_regular_timelike_room
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
:
 let p:=c30rTod5LiftArmScreen (A.θ i)
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀s∈Icc (0:ℝ) 1,let h:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ i)
 let v:=physicalSharpArmAxis (W.vel p)
 c30rTod6PhysicalAxisReceipt (h p) γ v ((1-s)/(1+s))
   (c30rTod6ActualAxisScale s γ v (W.electric p) (W.magnetic p) (W.twist p)) ∧
 (∀z∈U,chartB (fun _=>h z) 0 (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)<0 ∧
    c30rTod6RegularTime ⬝ᵥ ((h z)⁻¹ *ᵥ c30rTod6RegularTime)<0) ∧
 actualGraphFaceMetricPull h=h ∧
 (∀z∈U,0<z 0→0<z 1→h z=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) z):=by
 classical
 intro p
 obtain ⟨U,pu,sub,rev,field,_⟩:=the_same_true_normal_chart_at_every_actual_fully_or_partly_attained_positive_gravity_mark_admits_one_smooth_Lorentzian_opposite_reflection_on_a_common_open_physical_parameter_room_with_all_normal_and_angular_words_uniformly_flat H G adm Qe κ T a d gt dp i A W ret
 refine ⟨U,pu,sub,rev,?_⟩
 intro s hs h γ v
 obtain ⟨_,sym,maps,inertia,closed,phys,_⟩:=field s hs
 have za:p 0=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 have zb:p 1=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 have hx:h p=W.g s p:=closed p pu (by rw [za]) (by rw [zb])
 refine ⟨?_,?_,maps,phys⟩
 · rw [hx]
   exact c30rTod6_actual_mixed_regular_axis_coefficients Qe adm A W s hs
 · intro z hz
   exact ⟨(inertia z hz).2.1, c30rTod6_inverse_regular_time_of_same_signed_inertia (h z) (sym z) (inertia z hz)⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_ordinary_same_physical_regular_timelike_room
#print axioms EMClassification.C30RSeatEnds.c30rTod6_mixed_same_physical_regular_timelike_room
