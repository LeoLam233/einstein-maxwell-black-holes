import C30RSeatEndsARegularPhysicalReturnOnlyOnThePositiveWedgeAlreadyFixesEveryTrueBalancedCoframeWordAndItsOwnFirstNormalJetAtTheMissingAngularMarkR2
open Set Filter Function Metric TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 WedgeEdge Tod3.ChartCovariance
noncomputable section
local notation "E" => SpaceTimeModel

private theorem boundOnOneLine {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
 (y v:V)(t:ℝ)(tp:0≤t)(f:V→ℝ)(B:ℝ)
 (h:∀s∈Icc (0:ℝ) t,DifferentiableAt ℝ f (y+s • v) ∧ |fderiv ℝ f (y+s • v) v|≤B):
 |f (y+t • v)-f y|≤B*t:=by
 let g:=fun s:ℝ=>f (y+(s*t) • v)
 let dg:=fun s:ℝ=>t*fderiv ℝ f (y+(s*t) • v) v
 have inside{s:ℝ}(hs:s∈Icc (0:ℝ) 1):s*t∈Icc (0:ℝ) t:=⟨mul_nonneg hs.1 tp,mul_le_of_le_one_left tp hs.2⟩
 have deriv(s:ℝ)(hs:s∈Icc (0:ℝ) 1):HasDerivAt g (dg s) s:=by
   have q:HasDerivAt (fun z:ℝ=>z*t) t s:=by simpa only [id_eq,one_mul] using (hasDerivAt_id s).mul_const t
   have d:=(h _ (inside hs)).1.hasFDerivAt.comp_hasDerivAt s ((q.smul_const v).const_add y)
   change HasDerivAt (fun z:ℝ=>f (y+(z*t) • v)) (fderiv ℝ f (y+(s*t) • v) (t • v)) s at d
   simpa only [g,dg,map_smul,smul_eq_mul] using d
 have bound(s:ℝ)(hs:s∈Ico (0:ℝ) 1):‖dg s‖≤B*t:=by
   rw [Real.norm_eq_abs,show dg s=t*fderiv ℝ f (y+(s*t) • v) v from rfl,abs_mul,abs_of_nonneg tp,mul_comm B t]
   exact mul_le_mul_of_nonneg_left (h _ (inside ⟨hs.1,hs.2.le⟩)).2 tp
 have out:=norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=g) (fun s hs=>(deriv s hs).hasDerivWithinAt) bound
 simpa only [g,one_mul,zero_mul,zero_smul,add_zero,Real.norm_eq_abs] using out

private theorem cwSmooth(κ m:ℝ)(O:Opens E)(f:E→ℝ)(hs:ContDiffOn ℝ ∞ f O)(I:List Ix4):
 ContDiffOn ℝ ∞ (originalMixedPhysicalCoframeWord κ m I f) O:=by
 have legs(i:Ix4):ContDiff ℝ ∞ (originalMixedPhysicalDifferentiationLeg κ i):=by
   by_cases h:i=0
   · simp only [originalMixedPhysicalDifferentiationLeg,h,if_true];exact (((axisRead 0).contDiff.smul contDiff_const).sub ((axisRead 1).contDiff.smul contDiff_const)).const_smul κ
   · by_cases h':i=1
     · simp only [originalMixedPhysicalDifferentiationLeg,h,h',if_false,if_true];exact ((axisRead 0).contDiff.smul contDiff_const).add ((axisRead 1).contDiff.smul contDiff_const)
     · have func : originalMixedPhysicalDifferentiationLeg κ i = (fun _:E=>eAxis i) := by funext z;simp [originalMixedPhysicalDifferentiationLeg,h,h']
       rw [func];exact contDiff_const
 induction I with
 | nil=>exact hs
 | cons i I ih=>exact ((ih.fderiv_of_isOpen O.isOpen (by simp)).clm_apply (legs i).contDiffOn).add (contDiffOn_const.mul ih)

/-- The stationary return is used only on the genuine positive quadrant. 
The compact family of diagonal line segments lies in the domain of the
written tensor extension, not in any artificially completed spacetime. -/
theorem the_material_one_sided_stationary_law_itself_pays_the_sharp_quadratic_and_linear_estimates_after_every_native_coframe_word_up_to_a_missing_original_origin
 (κ a:ℝ)(gt:1<a)(O:Opens E)(K:Set E)(kc:IsCompact K)(w:ℝ)(wp:0<w)(g:Cov2)
 (smooth:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
 (axis:∀y∈K,0≤y 0 ∧ 0≤y 1 ∧ gncActualFourQuadrantBoostCL a y=y)
 (stay:∀y∈K,∀t∈Icc (0:ℝ) w,y+t • (eAxis 0+eAxis 1)∈O)
 (inv:∀y∈K,∀i j,∀ᶠ z in 𝓝 y,0<z 0→0<z 1→g z i j=actualFaceBoostScalar a i*actualFaceBoostScalar a j*g (gncActualFourQuadrantBoostCL a z) i j)
 (I:List Ix4)(i j:Ix4):
 let m:ℝ:=((actualFaceBoostExponent i+actualFaceBoostExponent j:ℤ):ℝ)
 let u:=originalMixedPhysicalCoframeWord κ m I (fun z=>g z i j)
 ∃B≥0,∀y∈K,∀t∈Icc (0:ℝ) w,let z:=y+t • (eAxis 0+eAxis 1)
 (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j=1→|u z-u y|≤B*t^2) ∧
 (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j≠1→|u z|≤B*t):=by
 intro m u
 let v:=eAxis 0+eAxis 1
 let p:=fun z=>fderiv ℝ u z v
 let q:=fun z=>fderiv ℝ p z v
 have us:ContDiffOn ℝ ∞ u O:=cwSmooth _ _ _ _ (smooth i j) I
 have ps:ContDiffOn ℝ ∞ p O:=(us.fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const
 have qs:ContDiffOn ℝ ∞ q O:=(ps.fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const
 let L:=fun z:ℝ×E=>z.2+z.1 • v
 let Z:=L '' (Icc (0:ℝ) w×ˢK)
 have lc:Continuous L:=continuous_snd.add (continuous_fst.smul continuous_const)
 have zc:IsCompact Z:=(isCompact_Icc.prod kc).image lc
 have inc:Z⊆O:=by rintro _ ⟨⟨t,y⟩,⟨h,k⟩,rfl⟩;exact stay y k t h
 obtain ⟨M,bp⟩:=zc.bddAbove_image (ps.continuousOn.mono inc).abs
 obtain ⟨N,bq⟩:=zc.bddAbove_image (qs.continuousOn.mono inc).abs
 let B:=max (max M N) 0
 have nn:0≤B:=le_max_right _ _
 refine ⟨B,nn,?_⟩
 intro y ky t ht z
 have inside(s:ℝ)(h:s∈Icc (0:ℝ) t):s∈Icc (0:ℝ) w:=⟨h.1,h.2.trans ht.2⟩
 have ip(s:ℝ)(h:s∈Icc (0:ℝ) w):y+s • v∈Z:=⟨(s,y),⟨h,ky⟩,rfl⟩
 have lp(s:ℝ)(h:s∈Icc (0:ℝ) w):|p (y+s • v)|≤B:=(bp (mem_image_of_mem _ (ip s h))).trans ((le_max_left _ _).trans (le_max_left _ _))
 have lq(s:ℝ)(h:s∈Icc (0:ℝ) w):|q (y+s • v)|≤B:=(bq (mem_image_of_mem _ (ip s h))).trans ((le_max_right _ _).trans (le_max_left _ _))
 have ny:y∈O:=by simpa only [zero_smul,add_zero] using stay y ky 0 ⟨le_rfl,wp.le⟩
 have jet:=the_positive_quadrant_return_at_a_possibly_missing_origin_pays_the_closed_value_and_both_normal_derivatives_of_every_actual_stationary_radial_angular_coframe_word κ m
    (actualFaceBoostScalar a i*actualFaceBoostScalar a j) a O (fun z=>g z i j) (smooth i j) y ny (axis y ky).1 (axis y ky).2.1 (axis y ky).2.2 (inv y ky i j) I
 have one(s:ℝ)(h:s∈Icc (0:ℝ) w):|p (y+s • v)-p y|≤B*s:=
   boundOnOneLine y v s h.1 p B (fun t ht'=>⟨(ps.contDiffAt (O.isOpen.mem_nhds (stay y ky t ⟨ht'.1,ht'.2.trans h.2⟩))).differentiableAt (by simp),lq t ⟨ht'.1,ht'.2.trans h.2⟩⟩)
 constructor
 · intro even
   have vanish(b:Ix4)(sg:actualGraphFaceMetricSign b= -1):fderiv ℝ u y (eAxis b)=0:=by
     let r:=fderiv ℝ u y (eAxis b)
     have jr:r=((i::j::[b]).map (actualFaceBoostScalar a)).prod*r:=by simpa only [r,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc] using jet.2 b
     have rv:=actualFace_boost_invariant_coefficient_even a r gt (i::j::[b]) jr
     have neg:r= -r:=by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←mul_assoc,even,one_mul,sg,neg_one_mul] using rv
     linarith only [neg]
   have dz:p y=0:=by change fderiv ℝ u y (eAxis 0+eAxis 1)=0;rw [map_add,vanish 0 (by norm_num [actualGraphFaceMetricSign]),vanish 1 (by rfl),add_zero]
   have B':=boundOnOneLine y v t ht.1 u (B*t) (fun s h=>⟨(us.contDiffAt (O.isOpen.mem_nhds (stay y ky s (inside s h)))).differentiableAt (by simp),by
      have b:=one s (inside s h);rw [dz,sub_zero] at b;exact b.trans (mul_le_mul_of_nonneg_left h.2 nn)⟩)
   change |u (y+t • v)-u y|≤B*t^2
   exact B'.trans_eq (by ring)
 · intro odd
   have jv:u y=([i,j].map (actualFaceBoostScalar a)).prod*u y:=by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc] using jet.1
   have par:=actualFace_boost_invariant_coefficient_even a (u y) gt [i,j] jv
   have red:u y=(actualGraphFaceMetricSign i*actualGraphFaceMetricSign j)*u y:=by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using par
   have uy:u y=0:=by
     rcases mul_eq_zero.mp (show (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j-1)*u y=0 by linarith only [red]) with q|q
     · exact False.elim (odd (sub_eq_zero.mp q))
     · exact q
   have z':=boundOnOneLine y v t ht.1 u B (fun s h=>⟨(us.contDiffAt (O.isOpen.mem_nhds (stay y ky s (inside s h)))).differentiableAt (by simp),lp s (inside s h)⟩)
   rw [uy,sub_zero] at z';exact z'
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_material_one_sided_stationary_law_itself_pays_the_sharp_quadratic_and_linear_estimates_after_every_native_coframe_word_up_to_a_missing_original_origin
