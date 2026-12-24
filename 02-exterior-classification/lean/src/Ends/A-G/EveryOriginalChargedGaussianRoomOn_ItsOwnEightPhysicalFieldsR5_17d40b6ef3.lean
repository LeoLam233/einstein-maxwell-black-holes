import C30RSeatEndsTheTwelveGenuineGaussianLimitPricesControlEveryOriginalMetricAndFaradayTensorComponentOnCompactRescaledRoomsInEveryDifferentialOrderR6
import C30RSeatEndsTheNativeChargedHorizonRoomsOfOneCountedZeroGravityEndRetainThePhysicalPositiveScreenAndTheirOriginalElectricAndMagneticReadingsInThatSameAtlasR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]


/-- The eight physical fields of this exact, already chosen chart have
all-order O(ε) on compact material windows. Equality with the chosen atlas
is certified by uniqueness of the limit of the same old g,F, not by matching
two independently chosen Gaussian writers. -/
theorem every_actual_charged_room_of_the_original_counted_Gaussian_has_the_linear_price_in_every_native_word_of_its_same_physical_metric_and_Faraday_limits
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀(i:↥c.val)(A:OriginalNativeChargedHorizonRoom H j i),
 let Y:=originalChargedGaussianAngularWriter j i
 let g:=restMassActualNativeSpacetimeTensorPull Y H.g
 let F:=restMassActualNativeSpacetimeTensorPull Y H.F
 ∃w>0,∃d>0,w≤A.w ∧ d≤A.d ∧
  let U:=originalChargedGaussianWrittenRoom w (Metric.ball (chartAt Ω i i) d)
  ∀K:Set E,IsCompact K→K⊆U→∀k l:Ix4,
    GenuineCompactMaterialJetLimit U K (fun ε z=>actualCoordinatePull (actualNHDilation ε) g z k l) (fun z=>A.A.metric z k l) ∧
    GenuineCompactMaterialJetLimit U K (fun ε z=>actualCoordinatePull (actualNHDilation ε) F z k l) (fun z=>A.A.field z k l):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 intro Q j i A Y g F
 let e:=chartAt Ω i
 let b:=e i
 let X:=fun z:ℝ×(ℝ×Ω)=>j z.1 (z.2.1,e.symm z.2.2)
 obtain ⟨O,oo,bO,ot,δ,dp,field,all,_⟩:=model.1 i
 let K:=actualSingleNullCollarRead
 let W:=originalChargedGaussianWrittenRoom δ O
 let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
 let ell:=gncActualNormalizedRadialQuotient (fun z=>f z+2*0)
 let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
 let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
 let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
 let S:=fun (k l:Ix4)(z:E)=>F z k l
 let X₂:=gncActualNormalizedRadialQuotient (S 0 2);let X₃:=gncActualNormalizedRadialQuotient (S 0 3)
 let L:=actualNHReferenceRadialScaleCL 0
 obtain ⟨repr,ef,w,wp,d,dd,bd,words⟩:=
   the_genuine_zero_gravity_Einstein_Maxwell_Gaussian_arm_itself_has_its_uniform_linear_limit_for_every_scaled_word_of_all_twelve_actual_metric_and_Faraday_coefficients H X T (orientedStationaryTime up T) δ tp dp O oo b bO field all
 obtain ⟨tube,norm,_,_,_⟩:=field
 obtain ⟨wo,seg,_,_,gs,fs,sym,alt,_,_⟩:=tube
 obtain ⟨ls,hs₂,hs₃,_,_,_⟩:=norm
 let w':=min (min w δ) A.w
 let d':=min d A.d
 have wp':0<w':=lt_min (lt_min wp dp) A.positive.1
 have dp':0<d':=lt_min dd A.positive.2
 let U:=originalChargedGaussianWrittenRoom w' (Metric.ball b d')
 let U':=originalChargedGaussianWrittenRoom w (Metric.ball b d)
 have wu:w'≤w:=(min_le_left _ _).trans (min_le_left _ _)
 have wd:w'≤δ:=(min_le_left _ _).trans (min_le_right _ _)
 have wa:w'≤A.w:=min_le_right _ _
 have da:d'≤A.d:=min_le_right _ _
 have incl:U⊆U':=fun _ z=>⟨⟨(neg_le_neg wu).trans_lt z.1.1,z.1.2.trans_le wu⟩,z.2.1,Metric.ball_subset_ball (min_le_left d A.d) z.2.2⟩
 have inc:U⊆W:=fun _ z=>⟨⟨(neg_le_neg wd).trans_lt z.1.1,z.1.2.trans_le wd⟩,z.2.1,bd (Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left d A.d) z.2.2))⟩
 have ac:U⊆originalChargedGaussianWrittenRoom A.w (Metric.ball b A.d):=fun _ z=>⟨⟨(neg_le_neg wa).trans_lt z.1.1,z.1.2.trans_le wa⟩,z.2.1,Metric.ball_subset_ball da z.2.2⟩
 have uo:IsOpen U:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
 have kL(z:SpaceTimeModel):K (L z)=(0,0,(K z).2.2):=by
   ext <;> simp [K,L,actualSingleNullCollarRead,actualNHReferenceRadialScaleCL,axisRead,eAxis]
 have mapL:MapsTo L W W:=by
   intro z hz;change K (L z)∈Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO);rw [kL]
   exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,hz.2.2⟩
 have shift {t:ℝ}(ht:t∈Ioo (0:ℝ) 1)(x:SpaceTimeModel)(xin:x∈W):actualNHDilation t x∈W:=by
   obtain ⟨_,rr,aa,bb⟩:=actualNH_same_native_dilation_axis_reads t x
   have xr:axisRead 1 x∈Ioo (-δ) δ:=xin.1
   have bound:|t*axisRead 1 x|<δ:=by
     rw [abs_mul,abs_of_pos ht.1]
     exact ((mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg (axisRead 1 x))).trans (le_of_eq (one_mul _))).trans_lt (abs_lt.mpr xr)
   have cc:(K (actualNHDilation t x)).2.2=(K x).2.2:=Prod.ext aa bb
   refine ⟨?_,mem_univ _,(show (K (actualNHDilation t x)).2.2∈O by rw [cc];exact xin.2.2)⟩
   change axisRead 1 (actualNHDilation t x)∈Ioo (-δ) δ
   rw [rr];exact abs_lt.mp bound
 have frepr:EqOn (actualDegenerateOriginalWrittenFaraday (S 0 1) X₂ X₃ (S 1 2) (S 1 3) (S 2 3)) F W:=by
   intro z hz
   have sk(i j:Ix4):F z i j= -F z j i:=congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m j i) (alt z)
   have diag(i:Ix4):F z i i=0:=by linarith only [sk i i]
   obtain ⟨ce₂,ce₃⟩:=ef z hz
   have h₂':F z 0 2=axisRead 1 z*X₂ z:=ce₂
   have h₃':F z 0 3=axisRead 1 z*X₃ z:=ce₃
   ext i j
   fin_cases i <;> fin_cases j <;>
     first | rfl | exact (diag _).symm | exact h₂'.symm | exact h₃'.symm
           | exact (sk _ _).symm
           | exact (congrArg Neg.neg h₂'.symm).trans (sk _ _).symm
           | exact (congrArg Neg.neg h₃'.symm).trans (sk _ _).symm

 have xs₂:ContDiffOn ℝ ∞ X₂ W:=gnc_actual_normalized_radial_quotient_smooth_in_same_room _ W W wo wo (fs 0 2) seg
 have xs₃:ContDiffOn ℝ ∞ X₃ W:=gnc_actual_normalized_radial_quotient_smooth_in_same_room _ W W wo wo (fs 0 3) seg
 have dl(ε:ℝ):ContDiff ℝ ∞ (actualNHDilation ε):=by
   have eq:(fun y=>gncActualFourQuadrantBoostCL ε⁻¹ y)=actualNHDilation ε:=funext (gnc_actual_four_quadrant_boost_is_same_linear_map _)
   rw [←eq];exact (gncActualFourQuadrantBoostCL ε⁻¹).contDiff
 let G₀:=actualNHTailMetric (ell∘ L) (h₂∘ L) (h₃∘ L) (p∘ L) (q∘ L) (s∘ L)
 let F₀:=actualDegenerateOriginalWrittenFaraday (S 0 1∘ L) (X₂∘ L) (X₃∘ L) (fun _=>0) (fun _=>0) (S 2 3∘ L)
 have get(K':Set E)(kc:IsCompact K')(ku:K'⊆U):∀k l:Ix4,
   GenuineCompactMaterialJetLimit U K' (fun ε z=>actualCoordinatePull (actualNHDilation ε) g z k l) (fun z=>G₀ z k l) ∧
   GenuineCompactMaterialJetLimit U K' (fun ε z=>actualCoordinatePull (actualNHDilation ε) F z k l) (fun z=>F₀ z k l):=by
   apply the_true_gaussian_and_maxwell_tensor_limits_are_uniformly_linear_in_every_full_material_word_on_the_actual_compact_window U K' W uo kc ku (fun ε ep z hz=>shift ep z (inc hz)) g F ell h₂ h₃ p q s (S 0 1) X₂ X₃ (S 1 2) (S 1 3) (S 2 3) repr frepr
   intro v vq
   have regular:ContDiffOn ℝ ∞ v W:=by
     rcases vq with h|h|h|h|h|h|h|h|h|h|h|h <;>rw [h] <;>
       first | exact ls | exact hs₂ | exact hs₃ | exact gs 2 2 | exact gs 2 3 | exact gs 3 3 | exact xs₂ | exact xs₃
             | exact fs 0 1 | exact fs 1 2 | exact fs 1 3 | exact fs 2 3
   apply genuineCompactMaterialJetLimit_of_its_original_normalized_word_price uo ku _ _ (fun ε ep=>regular.comp (dl ε).contDiffOn (fun z hz=>shift ep z (inc hz))) (regular.comp L.contDiff.contDiffOn (fun _ hz=>mapL (inc hz)))
   intro I
   obtain ⟨B,pB,Bp⟩:=words v vq I
   exact ⟨B,pB,fun ε ep z Z=>Bp ε ep z (incl (ku Z))⟩
 let ε:=fun n:ℕ=>(1/2:ℝ)^n*(1/2)
 have pos:∀n,ε n∈Ioo (0:ℝ) 1:=by
   intro n;change (1/2:ℝ)^n*(1/2)∈Ioo 0 1
   have pn: (1/2:ℝ)^n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
   exact ⟨by positivity,(mul_le_mul_of_nonneg_right pn (by norm_num : (0:ℝ)≤1/2)).trans_lt (by norm_num)⟩
 have lim:Tendsto ε atTop (𝓝 0):=by simpa only [ε,zero_mul] using
   ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num)).mul_const (1/2))
 have point{v:ℝ→E→ℝ}{h:E→ℝ}(z:E)(R:GenuineCompactMaterialJetLimit U {z} v h):
     Tendsto (fun n=>v (ε n) z) atTop (𝓝 (h z)):=by
   obtain ⟨B,hB,pr⟩:=R.rate []
   have res:Tendsto (fun n=>B*ε n) atTop (𝓝 0):=by simpa only [mul_zero] using (tendsto_const_nhds (x:=B)).mul lim
   rw [Metric.tendsto_nhds]
   intro a ap
   filter_upwards [res.eventually (Iio_mem_nhds ap)] with n h
   rw [Real.dist_eq]
   exact (pr _ (pos n) z (mem_singleton _)).trans_lt h
 have same(z:E)(Z:z∈U)(k l:Ix4):G₀ z k l=A.A.metric z k l ∧ F₀ z k l=A.A.field z k l:=by
   obtain ⟨gR,fR⟩:=get {z} isCompact_singleton (singleton_subset_iff.mpr Z) k l
   have ref:=A.jet ε pos lim z (ac Z)
   exact ⟨tendsto_nhds_unique (point z gR) ((ref.1 k l).first.value),tendsto_nhds_unique (point z fR) ((ref.2 k l).value)⟩
 refine ⟨w',wp',d',dp',wa,da,?_⟩
 intro Uactual S' compact sub k l
 have transplant{v:ℝ→E→ℝ}{h h':E→ℝ}(r:GenuineCompactMaterialJetLimit U S' v h)(eq:EqOn h h' U):
       GenuineCompactMaterialJetLimit U S' v h':=by
     refine ⟨r.smooth,r.limit.congr eq.symm,?_⟩
     intro I
     obtain ⟨B,b₀,rate⟩:=r.rate I
     refine ⟨B,b₀,fun t tr z Z=>?_⟩
     rw [actualNH_native_word_agrees_on_the_same_open_room U uo I (fun y=>v t y-h' y) (fun y=>v t y-h y) (fun y h=>congrArg (fun q:ℝ=>v t y-q) (eq h).symm) (sub Z)]
     exact rate t tr z Z
 exact ⟨transplant (get S' compact sub k l).1 (fun z h=>(same z h k l).1),transplant (get S' compact sub k l).2 (fun z h=>(same z h k l).2)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_charged_room_of_the_original_counted_Gaussian_has_the_linear_price_in_every_native_word_of_its_same_physical_metric_and_Faraday_limits
