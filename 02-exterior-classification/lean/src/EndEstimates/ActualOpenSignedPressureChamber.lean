import C30RTod6UniformRealPressureAtFiniteEnds
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ × ℝ
local notation "MP" => Matrix Ix4 Ix4 ℝ

/-- When both physical limits coincide, a bounded direction cutoff need not itself
have a limiting direction for its interpolation to be continuous. -/
private theorem true_blending_is_continuous_where_the_actual_limits_coincide
 {X:Type*}[TopologicalSpace X](f g c:X→ℝ)(p:X)(fc:ContinuousAt f p)(gc:ContinuousAt g p)
 (eq:f p=g p)(c0:∀x,0≤c x)(c1:∀x,c x≤1):
 ContinuousAt (fun x=>g x+c x*(f x-g x)) p:=by
 have ep:g p+c p*(f p-g p)=g p:=by rw [eq];ring
 apply Metric.tendsto_nhds.mpr
 intro e he
 have F:=Metric.tendsto_nhds.mp fc.tendsto e he
 have G:=Metric.tendsto_nhds.mp gc.tendsto e he
 filter_upwards [F,G] with q fnear gnear
 rw [Real.dist_eq,eq] at fnear
 rw [Real.dist_eq] at gnear
 change dist (g q+c q*(f q-g q)) (g p+c p*(f p-g p))<e
 rw [ep,Real.dist_eq]
 have u:=abs_lt.mp fnear
 have v:=abs_lt.mp gnear
 have lo: -e*(c q)≤(f q-g p)*(c q):=mul_le_mul_of_nonneg_right u.1.le (c0 q)
 have hi: (f q-g p)*(c q)≤e*(c q):=mul_le_mul_of_nonneg_right u.2.le (c0 q)
 by_cases hq:c q=1
 · simpa only [hq,one_mul,show g q+(f q-g q)-g p=f q-g p by ring] using fnear
 · have pos:0<1-c q:=sub_pos.mpr (lt_of_le_of_ne (c1 q) hq)
   have lo': -e*(1-c q)<(g q-g p)*(1-c q):=mul_lt_mul_of_pos_right v.1 pos
   have hi': (g q-g p)*(1-c q)<e*(1-c q):=mul_lt_mul_of_pos_right v.2 pos
   apply abs_lt.mpr;constructor <;> linarith only [show g q+c q*(f q-g q)-g p=(f q-g p)*c q+(g q-g p)*(1-c q) by ring,lo,lo',hi,hi',show e*c q+e*(1-c q)=e by ring,show (-e)*c q+(-e)*(1-c q)= -e by ring]

/-- Joint continuity of the actual reflected matrix through a real or virtual angular
origin, in the original deformation parameter and the spatial point. -/
theorem c30rTod6_actual_blended_metric_jointly_continuous_at_its_angular_axis
 (g:ℝ→Cov2)(s:ℝ)(p:E)(zero:actualGraphNormalRadius p=0)
 (sm:∀ i j,ContinuousAt (fun v:ℝ×E=>g v.1 v.2 i j) (s,p))
 (invar:actualGraphFaceMetricPull (g s) p=g s p):
 ContinuousAt (fun v:ℝ×E=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g v.1)) v.2) (s,p):=by
 let J:=actualFaceReflectLinear
 have same:J p=p:=actualFaceReflectLinear_fixes_axis p zero
 have fb:Continuous (fun w:ℝ×E=>(w.1,J w.2)):=continuous_fst.prodMk (J.continuous.comp continuous_snd)
 let wt:=fun w:ℝ×E=>actualFaceNullAngularSwitch w.2
 have c0(w:ℝ×E):0≤wt w:=by
   let t:=actualFaceNullAngularRead w.2
   change 0≤(1+Real.smoothTransition t-Real.smoothTransition (-t))/2
   linarith only [Real.smoothTransition.nonneg t,Real.smoothTransition.le_one (-t)]
 have c1(w:ℝ×E):wt w≤1:=by
   let t:=actualFaceNullAngularRead w.2
   change (1+Real.smoothTransition t-Real.smoothTransition (-t))/2≤1
   linarith only [Real.smoothTransition.le_one t,Real.smoothTransition.nonneg (-t)]
 have raw(i j:Ix4):ContinuousAt (fun w:ℝ×E=>actualFaceNullBlendedMetric (g w.1) w.2 i j) (s,p):=by
   let F:=fun w:ℝ×E=>g w.1 w.2 i j
   let b:=actualGraphFaceMetricSign i*actualGraphFaceMetricSign j
   let G:=fun w:ℝ×E=>b*g w.1 (J w.2) i j
   have x:ContinuousAt F (s,J p):=by rw [same]; exact sm i j
   have bc:ContinuousAt G (s,p):=continuousAt_const.mul (ContinuousAt.comp (g:=F) (f:=fun w:ℝ×E=>(w.1,J w.2)) (x:=(s,p)) x fb.continuousAt)
   have eq:F (s,p)=G (s,p):=by
     have h:=congrArg (fun Z:MP=>Z i j) invar
     change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*g s (actualGraphSpacetimeFaceReflect p) i j=g s p i j at h
     rw [←actualFaceReflectLinear_reads_same] at h
     exact h.symm
   have rr:=true_blending_is_continuous_where_the_actual_limits_coincide F G wt (s,p) (sm i j) bc eq c0 c1
   convert rr using 1
   funext w
   change _=b*g w.1 (J w.2) i j+wt w*(g w.1 w.2 i j-b*g w.1 (J w.2) i j)
   dsimp only [J];rw [actualFaceReflectLinear_reads_same];rfl
 exact continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (fun j=>((raw i j).add (raw j i)).div_const 2))

def c30rTod6LoadedRegularGram (μ ν:ℝ)(K:MP):MP:=
 (c30rTod6UnequalRegularColumns μ ν).transpose*K*c30rTod6UnequalRegularColumns μ ν

def c30rTod6MeasuredGraphPrice (M:MP)(a:ℝ)(b:Ω):ℝ:=
 -(dotProduct (![1,-a,-b.1,-b.2]:Ix4→ℝ) (M⁻¹ *ᵥ ![1,-a,-b.1,-b.2]))

private theorem actual_reg_gram_continuous {X:Type*}[TopologicalSpace X]
 (M:X→MP)(μ ν:X→ℝ)(x:X)(mc:ContinuousAt M x)(uc:ContinuousAt μ x)(vc:ContinuousAt ν x):
 ContinuousAt (fun q=>c30rTod6LoadedRegularGram (μ q) (ν q) (M q)) x:=by
 let B:=fun q=>c30rTod6UnequalRegularColumns (μ q) (ν q)
 have bc:ContinuousAt B x:=by
   apply continuousAt_pi.mpr; intro i; apply continuousAt_pi.mpr;intro j
   fin_cases i <;> fin_cases j <;> first | exact uc | exact vc | exact vc.neg | exact continuousAt_const
 have tc:ContinuousAt (fun q=>(B q).transpose) x:=by
   apply continuousAt_pi.mpr; intro i;apply continuousAt_pi.mpr;intro j
   exact (continuous_apply i).continuousAt.comp ((continuous_apply j).continuousAt.comp bc)
 exact (tc.mul mc).mul bc

private theorem actual_measured_graph_price_continuous {X:Type*}[TopologicalSpace X]
 (M:X→MP)(a:X→ℝ)(b:X→Ω)(x:X)(mc:ContinuousAt M x)(ac:ContinuousAt a x)(bc:ContinuousAt b x)
 (nd:(M x).det≠0):ContinuousAt (fun q=>c30rTod6MeasuredGraphPrice (M q) (a q) (b q)) x:=by
 have mi:ContinuousAt (fun q=>(M q)⁻¹) x:=by
   apply ContinuousAt.comp (g:=fun A:MP=>A⁻¹) _ mc
   apply continuousAt_matrix_inv
   have f:(Ring.inverse:ℝ→ℝ)=fun t=>t⁻¹:=funext Ring.inverse_eq_inv
   rw [f];exact continuousAt_inv₀ nd
 let v:=fun q=> (![1,-a q,-(b q).1,-(b q).2]:Ix4→ℝ)
 have cv(i:Ix4):ContinuousAt (fun q=>v q i) x:=by
   fin_cases i <;> first | exact continuousAt_const | exact ac.neg | exact (continuous_fst.continuousAt.comp bc).neg | exact (continuous_snd.continuousAt.comp bc).neg
 change ContinuousAt (fun q=> -(dotProduct (v q) ((M q)⁻¹ *ᵥ (v q)))) x
 apply ContinuousAt.neg
 apply tendsto_finsetSum;intro i _
 apply (cv i).mul
 change ContinuousAt (fun q=>∑ j:Ix4,((M q)⁻¹ i j)*(v q j)) x
 apply tendsto_finsetSum;intro j _
 exact ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp mi)).mul (cv j)

private theorem true_compact_margin_nearby {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
 (K:Set X)(kc:IsCompact K)(ne:K.Nonempty)(p:Y)(F:X×Y→ℝ)
 (con:∀a∈K,ContinuousAt F (a,p))(good:∀a∈K,0<F (a,p)):
 ∃δ>0,∃U:Opens Y,p∈U ∧ ∀a∈K,∀z∈U,δ<F (a,z):=by
 classical
 have atp:ContinuousOn (fun a=>F (a,p)) K:=fun a ak=>
   ((con a ak).comp (f:=fun t:X=>(t,p)) (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
 obtain ⟨b,hb,least⟩:=kc.exists_isMinOn ne atp
 let δ:=F (b,p)/2
 have dp:0<δ:=half_pos (good b hb)
 let V:=interior (F ⁻¹' Ioi δ)
 have all:K×ˢ({p}:Set Y)⊆V:=by
   rintro ⟨a,z⟩ ⟨ha,hz⟩
   have zz:z=p:=hz
   subst z
   have big:δ<F (a,p):=(half_lt_self (good b hb)).trans_le (least ha)
   exact mem_interior_iff_mem_nhds.mpr ((con a ha).preimage_mem_nhds (isOpen_Ioi.mem_nhds big))
 obtain ⟨T,U,_,uo,KT,pu,inc⟩:=generalized_tube_lemma kc isCompact_singleton isOpen_interior all
 refine ⟨δ,dp,⟨U,uo⟩,pu (mem_singleton p),?_⟩
 intro a ha z hz
 exact (show V⊆F ⁻¹' Ioi δ from interior_subset) (inc ⟨KT ha,hz⟩)

def c30rTod6OpenPhysicalChamber (G:ℝ→Cov2)(p:E):Prop:=
 ∀ lo hi k:ℝ,0<lo→lo≤hi→0≤k→k<1→∃δ>0,∃Z:Opens (E×Ω),(p,(0:Ω))∈Z ∧
 ∀s∈Icc (0:ℝ) 1,∀μ∈Icc lo hi,∀ν∈Icc lo hi,∀a∈Icc (-k) k,∀z:E,∀b:Ω,
 (z,b)∈Z→δ<c30rTod6MeasuredGraphPrice (c30rTod6LoadedRegularGram μ ν (G s z)) a b

theorem c30rTod6_actual_signed_chamber_margin_from_its_physical_center_and_joint_values
 (G:ℝ→Cov2)(p:E)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)(L:ℝ→ℝ)
 (sy:∀a b,γ a b=γ b a)(po:∀a,a≠0→0<γ a a)
 (reg:∀s∈Icc (0:ℝ) 1,ContinuousAt (fun v:ℝ×E=>G v.1 v.2) (s,p))
 (axis:∀s∈Icc (0:ℝ) 1,c30rTod6PhysicalAxisReceipt (G s p) γ Y ((1-s)/(1+s)) (L s)):
 c30rTod6OpenPhysicalChamber G p:=by
 classical
 intro lo hi k lop lr kn kt
 let K:Set (ℝ×((ℝ×ℝ)×ℝ)):=Icc (0:ℝ) 1×ˢ((Icc lo hi×ˢIcc lo hi)×ˢIcc (-k) k)
 have kc:IsCompact K:=isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
 have ne:K.Nonempty:=⟨(0,((lo,lo),0)),⟨by simp,⟨⟨⟨le_rfl,lr⟩,⟨le_rfl,lr⟩⟩,⟨by linarith,kn⟩⟩⟩⟩
 let V:(ℝ×((ℝ×ℝ)×ℝ))×(E×Ω)→MP:=fun w=>c30rTod6LoadedRegularGram w.1.2.1.1 w.1.2.1.2 (G w.1.1 w.2.1)
 let F:((ℝ×((ℝ×ℝ)×ℝ))×(E×Ω))→ℝ:=fun w=>c30rTod6MeasuredGraphPrice (V w) w.1.2.2 w.2.2
 have center(t:ℝ×((ℝ×ℝ)×ℝ))(ht:t∈K):
   (V (t,(p,(0:Ω)))).det<0 ∧ 0<F (t,(p,(0:Ω))):=by
   let s:=t.1;let μ:=t.2.1.1;let ν:=t.2.1.2;let a:=t.2.2;let l:=(1-s)/(1+s)
   have hs:s∈Icc (0:ℝ) 1:=ht.1
   have mp:0<μ:=lt_of_lt_of_le lop ht.2.1.1.1
   have np:0<ν:=lt_of_lt_of_le lop ht.2.1.2.1
   have la:-k≤a:=ht.2.2.1
   have ar:a≤k:=ht.2.2.2
   have positive:0<1-a^2:=by nlinarith [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]
   have nonneg:0≤l:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
   let B:Ω→L[ℝ]Ω→L[ℝ]ℝ:=L s • c30rTod5NativeSharpEndScreen γ Y l
   have raw:=c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry γ sy po Y l nonneg
   have act:=axis s hs
   have bsy(x y:Ω):B x y=B y x:=by
     change L s*((c30rTod5NativeSharpEndScreen γ Y l) x y)=L s*((c30rTod5NativeSharpEndScreen γ Y l) y x)
     rw [raw.2.1 x y]
   have bpo(x:Ω)(nx:x≠0):0<B x x:=mul_pos act.1 (raw.2.2.2 _ nx)
   have lp:0<L s*μ*ν:=mul_pos (mul_pos act.1 mp) np
   let T:=actualUnequalRindlerStaticFourGram (L s*μ*ν) 1 1 1 1 B
   have e:V (t,(p,(0:Ω)))=T:=
     c30rTod6_unequal_regular_gram_is_the_actual_rindler_pressure_reader μ ν (L s) (G s p) B act.2.1
   have h:=c30rTod5_the_same_true_rindler_normal_plane_pays_the_exact_radial_comparison_clock_before_any_choice_of_angular_aperture
     B bsy bpo (L s*μ*ν) 1 1 1 1 (-a) lp zero_lt_one zero_lt_one zero_lt_one zero_lt_one
   refine ⟨e.symm ▸ h.1,?_⟩
   change 0 < -dotProduct (![1,-a,-(0:ℝ),-(0:ℝ)]:Ix4→ℝ) ((V (t,(p,(0:Ω))))⁻¹ *ᵥ ![1,-a,-(0:ℝ),-(0:ℝ)])
   rw [e]
   have price: -dotProduct (![1,-a,0,0]:Ix4→ℝ) (T⁻¹ *ᵥ ![1,-a,0,0])=(1-a^2)/(L s*μ*ν):=by simpa [T] using h.2.1
   simpa only [neg_zero,price] using (div_pos positive lp)
 have con(t:ℝ×((ℝ×ℝ)×ℝ))(ht:t∈K):ContinuousAt F (t,(p,(0:Ω))):=by
   let v:((ℝ×((ℝ×ℝ)×ℝ))×(E×Ω))→ℝ×E:=fun w=>(w.1.1,w.2.1)
   have vc:Continuous v:=by dsimp only [v];fun_prop
   have g:ContinuousAt (fun w=>G (v w).1 (v w).2) (t,(p,(0:Ω))) :=ContinuousAt.comp (g:=fun y:ℝ×E=>G y.1 y.2) (f:=v) (x:=(t,(p,(0:Ω)))) (reg t.1 ht.1) vc.continuousAt
   have vcon:ContinuousAt V (t,(p,(0:Ω))):=actual_reg_gram_continuous _ _ _ _ g (by fun_prop) (by fun_prop)
   exact actual_measured_graph_price_continuous _ _ _ _ vcon (by fun_prop) (by fun_prop) (center t ht).1.ne
 obtain ⟨δ,dp,Z,zp,price⟩:=true_compact_margin_nearby K kc ne (p,(0:Ω)) F con (fun t ht=>(center t ht).2)
 refine ⟨δ,dp,Z,zp,?_⟩
 intro s hs μ hm ν hn a ha z b hb
 exact price (s,((μ,ν),a)) ⟨hs,⟨⟨hm,hn⟩,ha⟩⟩ (z,b) hb

/-- The matrix evaluation on a point of the signed box is the real unequal
coordinate pull whenever that point is expressed in the regular physical coordinates. -/
theorem c30rTod6_whole_signed_pressure_uses_the_actual_unequal_coordinate_pull
 (μ ν:ℝ)(G:Cov2)(z:E)(a:ℝ)(b:Ω):
 c30rTod6MeasuredGraphPrice (c30rTod6LoadedRegularGram μ ν (G (c30rTod6PhysicalNullRelabel μ ν z))) a b =
 c30rTod6MeasuredGraphPrice (c30rTod6TrueScaledRegularPull μ ν G z) a b:=by
 rw [c30rTod6_true_regular_pull_at_original_point];rfl
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem c30rTod6_ordinary_positive_mark_has_one_open_box_for_the_real_deformation_all_bounded_null_units_and_all_strictly_subnull_meridian_slopes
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
 c30rTod6OpenPhysicalChamber (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))) p ∧
 ∀s∈Icc (0:ℝ) 1,let h:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 actualGraphFaceMetricPull h=h ∧
 (∀z∈U,0<z 0→0<z 1→h z=restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s) z):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold 𝓘(ℝ,Ω) ∞ ↥c.val:=model.2.1
 intro K J i
 obtain ⟨A,W,U,pu,sub,rev,field⟩:=c30rTod6_ordinary_same_physical_regular_timelike_room adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G ((chartAt Ω i) i)
 let v:=physicalSharpArmAxis (W.vel p)
 obtain ⟨_,_,_,_,_,_,sym⟩:=A.form
 have sy(a b:Ω):γ a b=γ b a:=by
   change chartB A.G p (c30rTod5LiftArmScreen a) (c30rTod5LiftArmScreen b)=chartB A.G p (c30rTod5LiftArmScreen b) (c30rTod5LiftArmScreen a)
   rw [chartB_eval,chartB_eval,Finset.sum_comm]
   congr 1;funext j;apply Finset.sum_congr rfl;intro k _
   rw [sym p k j,mul_comm ((c30rTod5LiftArmScreen a) k) ((c30rTod5LiftArmScreen b) j)]
 have po:=(c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A).1
 have both:=the_same_actual_ordinary_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter Qe adm A W 1 1 zero_lt_one zero_lt_one
 refine ⟨A,W,U,pu,sub,rev,?_,?_⟩
 · have zero:actualGraphNormalRadius p=0:=by simp [p,actualGraphNormalRadius,c30rTod5LiftArmScreen,eAxis]
   apply c30rTod6_actual_signed_chamber_margin_from_its_physical_center_and_joint_values _ p γ v (fun s=>c30rTod6ActualAxisScale s γ v (W.electric p) (W.magnetic p) (W.twist p)) sy po
   · intro s hs
     exact c30rTod6_actual_blended_metric_jointly_continuous_at_its_angular_axis W.g s p zero (fun j l=>(W.signed s hs p (sub pu) j l).continuousAt) (both s hs).2.1
   · intro s hs;exact (field s hs).1
 · intro s hs;exact (field s hs).2.2

theorem c30rTod6_mixed_positive_mark_has_one_open_box_for_the_real_deformation_all_bounded_null_units_and_all_strictly_subnull_meridian_slopes
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
:
 let p:=c30rTod5LiftArmScreen (A.θ i)
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 c30rTod6OpenPhysicalChamber (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))) p ∧
 ∀s∈Icc (0:ℝ) 1,let h:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 actualGraphFaceMetricPull h=h ∧
 (∀z∈U,0<z 0→0<z 1→h z=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) z):=by
 classical
 intro p
 obtain ⟨U,pu,sub,rev,field⟩:=c30rTod6_mixed_same_physical_regular_timelike_room H G adm Qe κ T a d gt dp i A W ret
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ i)
 let v:=physicalSharpArmAxis (W.vel p)
 have old:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H G κ A
 have sy:=old.2.1 i A.center
 have po:=old.2.2
 have both:=the_same_actual_mixed_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter Qe adm A W 1 1 zero_lt_one zero_lt_one
 refine ⟨U,pu,sub,rev,?_,?_⟩
 · have zero:actualGraphNormalRadius p=0:=by simp [p,actualGraphNormalRadius,c30rTod5LiftArmScreen,eAxis]
   apply c30rTod6_actual_signed_chamber_margin_from_its_physical_center_and_joint_values _ p γ v (fun s=>c30rTod6ActualAxisScale s γ v (W.electric p) (W.magnetic p) (W.twist p)) sy po
   · intro s hs
     exact c30rTod6_actual_blended_metric_jointly_continuous_at_its_angular_axis W.g s p zero (fun j l=>(W.signed s hs p (sub pu) j l).continuousAt) (both s hs).2.1
   · intro s hs;exact (field s hs).1
 · intro s hs;exact (field s hs).2.2

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_ordinary_positive_mark_has_one_open_box_for_the_real_deformation_all_bounded_null_units_and_all_strictly_subnull_meridian_slopes
#print axioms EMClassification.C30RSeatEnds.c30rTod6_mixed_positive_mark_has_one_open_box_for_the_real_deformation_all_bounded_null_units_and_all_strictly_subnull_meridian_slopes
