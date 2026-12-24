import C30RTod6EverySmoothSpatialGramReadingOfTwoTrueMovingEndPrimitiveBooksKeepsTheirFullSubcriticalJetRate
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

/-- All spatial jets of the same moving graph's smooth Gram reading
converge to its own zero-time horizon reading. The Bianchi/field
estimates enter only through the actual ambient matrix and weight;
neither the physical graph nor its stationary parameter is changed. -/
theorem c30rTod6_the_smooth_spatial_Gram_on_a_genuine_moving_end_roof_inherits_the_actual_zero_plane_horizon_model_with_every_subcritical_jet
 (p:V)(R η:ℝ)(Rp:0<R)(ηp:0<η)(O K:Set E)(oo:IsOpen O)(Kc:IsCompact K)(Kv:Convex ℝ K)(ko:K⊆O)
 (w:ℝ→V→ℝ)(G:ℝ→E→Mat)(a:ℝ→E→ℝ)(g:E→Mat)(a₀:E→ℝ)
 (f:((Mat×V)×(E×ℝ))→ℝ)(fs:ContDiff ℝ ∞ f)
 (ws:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (w ε) (ball p R))
 (gs:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (G ε) O)(as₀:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (a ε) O)
 (g₀s:ContDiffOn ℝ ∞ g O)(a₀s:ContDiffOn ℝ ∞ a₀ O)
 (gP:∀n:ℕ,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀y∈K,‖iteratedFDeriv ℝ n (G ε) y‖≤C)
 (aP:∀n:ℕ,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀y∈K,‖iteratedFDeriv ℝ n (a ε) y‖≤C)
 (refPrice:∃A≥0,∀ε∈Ioo (0:ℝ) η,∀y∈K,‖G ε y-g y‖≤A*ε ∧ |a ε y-a₀ y|≤A*ε)
 (jets:∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃C≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀y∈ball p R,
        ‖iteratedFDeriv ℝ n (w ε) y‖≤C*ε^γ):
 let z:=fun ε=>actualGraphTiltedRepackImmersion (w ε)
 let Z:=actualGraphTiltedRepackImmersion (fun _:V=>(0:ℝ))
 let slope:=fun ε x=>(actualGraphFullJetDisplay (w ε) x).2.2
 (∀ε∈Ioo (0:ℝ) η,MapsTo (z ε) (ball p R) K)→MapsTo Z (ball p R) K→
 ∀s∈Ioo (0:ℝ) 1,∀n:ℕ,∃C≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p (R/2),
    ‖iteratedFDeriv ℝ n (fun y=>f ((G ε (z ε y),slope ε y),(0,a ε (z ε y)))-
      f ((g (Z y),0),(0,a₀ (Z y)))) x‖≤C*ε^s:=by
 classical
 intro z Z slope live zeroLive
 obtain ⟨cg,cgp,bg⟩:=gP 0
 obtain ⟨ca,cap,ba⟩:=aP 0
 obtain ⟨dg,dgp,dbG⟩:=gP 1
 obtain ⟨da,dap,dbA⟩:=aP 1
 obtain ⟨ref,rp,bref⟩:=refPrice
 obtain ⟨c,cp,δ₁,d₁,hD⟩:=jets (1/2) (by constructor <;> norm_num) 1
 let δ:=min η (min 1 δ₁)
 have δp:0<δ:=lt_min ηp (lt_min zero_lt_one d₁)
 let J:=Ioo (0:ℝ) δ
 let pick(t:ℝ):J:=if h:t∈J then ⟨t,h⟩ else ⟨δ/2,half_pos δp,half_lt_self δp⟩
 let e:=fun t=>(pick t).val
 have he(t:ℝ):e t∈Ioo (0:ℝ) η:=⟨(pick t).property.1,(pick t).property.2.trans_le (min_le_left _ _)⟩
 have he1(t:ℝ):e t≤1:=(pick t).property.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
 have heD(t:ℝ):e t∈Ioo (0:ℝ) δ₁:=⟨(he t).1,(pick t).property.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
 have late(b:ℝ)(h:0<b):∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 b:=inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h))
 have eq:∀ᶠ t:ℝ in 𝓝[>] 0,e t=t:=(late δ δp).mono fun t ht=>by
   have ok:t∈J:=ht
   simp only [e,pick,dif_pos ok]
 have rj(S:Set V)(Sc:IsCompact S)(SU:S⊆ball p R):C30RTod6EachActualSpatialJetIsEventuallyBoundedOn (𝓝[>] (0:ℝ)) (fun t=>w (e t)) S:=by
   intro j
   obtain ⟨b,bp,θ,θp,h⟩:=jets (1/2) (by constructor <;> norm_num) j
   refine ⟨b,bp,?_⟩
   filter_upwards [eq,late θ θp,late 1 zero_lt_one] with t eqT ht h₁ x hx
   rw [eqT];exact (h t ht x (SU hx)).trans (mul_le_of_le_one_right bp (Real.rpow_le_one h₁.1.le h₁.2.le (by norm_num)))
 have pack:=c30rTod6_the_actual_Killing_conormal_book_of_a_moving_charged_end_graph_has_all_its_uniform_spatial_jets_from_the_ambient_fields_and_the_same_roof
   (𝓝[>] (0:ℝ)) (fun t=>w (e t)) (fun t=>G (e t)) (fun _ _=>(0:E)) (fun t=>a (e t))
   (ball p R) O K isOpen_ball oo ko (fun t=>ws _ (he t)) (fun t=>gs _ (he t)) (fun _=>contDiffOn_const) (fun t=>as₀ _ (he t))
   (fun t=>live _ (he t)) rj
   (fun n=>by obtain ⟨C,C0,h⟩:=gP n; exact ⟨C,C0,Eventually.of_forall (fun t=>h _ (he t))⟩)
   (by intro n; refine ⟨0,le_rfl,Eventually.of_forall (fun t z hz=>?_ )⟩; simp)
   (fun n=>by obtain ⟨C,C0,h⟩:=aP n; exact ⟨C,C0,Eventually.of_forall (fun t=>h _ (he t))⟩)
 let Y:ℝ→V→((Mat×V)×(E×ℝ)):=fun t x=>((G (e t) (z (e t) x),slope (e t) x),(0,a (e t) (z (e t) x)))
 let L:V→((Mat×V)×(E×ℝ)):=fun x=>((g (Z x),0),(0,a₀ (Z x)))
 let P:=actualAxisRepack.symm.toContinuousLinearMap
 have Zs:ContDiff ℝ ∞ Z:=P.contDiff.comp (contDiff_const.prodMk contDiff_id)
 have ls:ContDiffOn ℝ ∞ L (ball p R):=((g₀s.comp Zs.contDiffOn (fun _ hx=>ko (zeroLive hx))).prodMk contDiffOn_const).prodMk
      (contDiffOn_const.prodMk (a₀s.comp Zs.contDiffOn (fun _ hx=>ko (zeroLive hx))))
 have fixed(S:Set V)(Sc:IsCompact S)(SU:S⊆ball p R):C30RTod6EachActualSpatialJetIsEventuallyBoundedOn (𝓝[>] (0:ℝ)) (fun _=>L) S:=by
   intro n
   obtain ⟨b,hb⟩:=Sc.bddAbove_image ((ContinuousOn.continuousOn_iteratedFDeriv ls isOpen_ball (by simp : (n:ℕ∞ω)≤∞)).norm.mono SU)
   exact ⟨max 0 b,le_max_left _ _,Eventually.of_forall (fun _ x hx=>(hb (mem_image_of_mem _ hx)).trans (le_max_right _ _))⟩
 obtain ⟨gMax,gBound⟩:=Kc.bddAbove_image (g₀s.continuousOn.norm.mono ko)
 obtain ⟨aMax,aBound⟩:=Kc.bddAbove_image (a₀s.continuousOn.norm.mono ko)
 let slopeCap:=‖actualGraphWrittenDualCLM‖*c
 let cap:=max (max cg slopeCap) (max ca (max gMax (max 0 aMax)))
 have capP(t:ℝ)(x:V)(hx:x∈ball p R):‖Y t x‖≤cap:=by
    have zk:=live _ (he t) hx
    have g₂:‖G (e t) (z (e t) x)‖≤cg:=by simpa only [norm_iteratedFDeriv_zero] using bg _ (he t) _ zk
    have a₂:‖a (e t) (z (e t) x)‖≤ca:=by simpa only [norm_iteratedFDeriv_zero] using ba _ (he t) _ zk
    have d₁:‖fderiv ℝ (w (e t)) x‖≤c*(e t)^(1/2:ℝ):=by simpa only [norm_iteratedFDeriv_one] using hD _ (heD t) x hx
    have d₂:‖slope (e t) x‖≤slopeCap:=(actualGraphWrittenDualCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
       (d₁.trans (mul_le_of_le_one_right cp (Real.rpow_le_one (he t).1.le (he1 t) (by norm_num)))) (norm_nonneg _))
    change max (max _ _) (max ‖(0:E)‖ _) ≤ cap
    rw [norm_zero]
    exact max_le ((max_le_max g₂ d₂).trans (le_max_left _ _))
      ((max_le (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (le_max_of_le_left a₂)).trans (le_max_right _ _))
 have capQ(t:ℝ)(x:V)(hx:x∈ball p R):‖L x‖≤cap:=by
    have zk:=zeroLive hx
    have g₂:=gBound (mem_image_of_mem _ zk)
    have a₂:=aBound (mem_image_of_mem _ zk)
    change max (max ‖g (Z x)‖ ‖(0:V)‖) (max ‖(0:E)‖ ‖a₀ (Z x)‖) ≤ _
    simp only [norm_zero]
    dsimp only [cap]
    apply le_max_of_le_right;apply le_max_of_le_right
    exact max_le (max_le (le_max_of_le_left g₂) (le_max_of_le_right (le_max_left _ _)))
       (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_of_le_right a₂)))
 intro s hs n
 let γ:=(1+s)/2
 have sg:s<γ:=by dsimp [γ];linarith only [hs.2]
 have hg:γ∈Ioo (0:ℝ) 1:=by dsimp [γ];constructor <;> linarith only [hs.1,hs.2]
 obtain ⟨A,A0,θ,θp,height⟩:=jets γ hg 0
 obtain ⟨B,B0,θ',θp',grad⟩:=jets γ hg 1
 let C:=max (max (dg*(‖P‖*A)+ref) (‖actualGraphWrittenDualCLM‖*B)) (max 0 (da*(‖P‖*A)+ref))
 have Cp:0≤C:=le_max_of_le_right (le_max_left _ _)
 have price:∃b≥0,∀ᶠt:ℝ in 𝓝[>] 0,∀x∈ball p R,‖Y t x-L x‖≤b*t^γ:=by
    refine ⟨C,Cp,?_⟩
    filter_upwards [eq,late θ θp,late θ' θp',late δ δp] with t ht hθ hθ' hδ x hx
    have et:=he t
    have small:t≤t^γ:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hθ.1 (ht ▸ he1 t) hg.2.le
    have pow0:=Real.rpow_nonneg hθ.1.le γ
    have hval:‖w (e t) x‖≤A*t^γ:=by rw [ht];simpa only [norm_iteratedFDeriv_zero] using height t hθ x hx
    have hgrad:‖fderiv ℝ (w (e t)) x‖≤B*t^γ:=by rw [ht];simpa only [norm_iteratedFDeriv_one] using grad t hθ' x hx
    have sp:‖slope (e t) x‖≤(‖actualGraphWrittenDualCLM‖*B)*t^γ:=(actualGraphWrittenDualCLM.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
    have zk:=live _ et hx
    have z0:=zeroLive hx
    have dist:‖z (e t) x-Z x‖≤(‖P‖*A)*t^γ:=by
       have read:z (e t) x-Z x=P (w (e t) x,0):=by change P (w (e t) x,x)-P (0,x)=_;rw [←map_sub];simp
       rw [read]
       refine (P.le_opNorm _).trans ?_
       rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
       exact (mul_le_mul_of_nonneg_left hval (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
    have gm:=Convex.norm_image_sub_le_of_norm_fderiv_le
       (fun y hy=>(gs _ et).contDiffAt (oo.mem_nhds (ko hy)) |>.differentiableAt (by simp))
       (fun y hy=>show ‖fderiv ℝ (G (e t)) y‖≤dg by simpa only [norm_iteratedFDeriv_one] using dbG _ et y hy)
       Kv z0 zk
    have am:=Convex.norm_image_sub_le_of_norm_fderiv_le
       (fun y hy=>(as₀ _ et).contDiffAt (oo.mem_nhds (ko hy)) |>.differentiableAt (by simp))
       (fun y hy=>show ‖fderiv ℝ (a (e t)) y‖≤da by simpa only [norm_iteratedFDeriv_one] using dbA _ et y hy)
       Kv z0 zk
    obtain ⟨gerr,aerr⟩:=bref (e t) et (Z x) z0
    have rg:‖G (e t) (z (e t) x)-g (Z x)‖≤(dg*(‖P‖*A)+ref)*t^γ:=by
       calc _≤‖G (e t) (z (e t) x)-G (e t) (Z x)‖+‖G (e t) (Z x)-g (Z x)‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
            _≤dg*((‖P‖*A)*t^γ)+ref*t^γ:=add_le_add (gm.trans (mul_le_mul_of_nonneg_left dist dgp)) (gerr.trans (mul_le_mul_of_nonneg_left (ht.le.trans small) rp))
            _=_:=by ring
    have ra:‖a (e t) (z (e t) x)-a₀ (Z x)‖≤(da*(‖P‖*A)+ref)*t^γ:=by
       calc _≤‖a (e t) (z (e t) x)-a (e t) (Z x)‖+‖a (e t) (Z x)-a₀ (Z x)‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
            _≤da*((‖P‖*A)*t^γ)+ref*t^γ:=add_le_add (am.trans (mul_le_mul_of_nonneg_left dist dap)) (aerr.trans (mul_le_mul_of_nonneg_left (ht.le.trans small) rp))
            _=_:=by ring
    change max (max ‖G (e t) (z (e t) x)-g (Z x)‖ ‖slope (e t) x-0‖) (max ‖(0:E)-0‖ ‖a (e t) (z (e t) x)-a₀ (Z x)‖)≤C*t^γ
    simp only [sub_zero,norm_zero]
    exact max_le (max_le (rg.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) pow0))
       (sp.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) pow0)))
      (max_le (mul_nonneg Cp pow0) (ra.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) pow0)))
 obtain ⟨b,bp,h⟩:=c30rTod6_the_difference_of_two_smooth_readings_on_a_single_bounded_end_primitive_family_has_every_interior_spatial_subcritical_jet
   (𝓝[>] (0:ℝ)) id Y (fun _=>L) f fs p (R/2) R γ s cap (half_pos Rp) (half_lt_self Rp) sg
    pack.1 (fun _=>ls) capP capQ ((late 1 zero_lt_one).mono fun _ h=>⟨h.1,h.2.le⟩)
    price pack.2 fixed n
 have due:∀ᶠ t:ℝ in 𝓝[>] 0,∀x∈closedBall p (R/2),‖iteratedFDeriv ℝ n (fun y=>f ((G t (z t y),slope t y),(0,a t (z t y)))-f (L y)) x‖≤b*t^s:=by
   filter_upwards [eq,h] with t et pay
   simpa only [Y,et,id_eq] using pay
 obtain ⟨δ',pos,inside⟩:=Metric.mem_nhdsWithin_iff.mp due
 exact ⟨b,bp,δ',pos,fun ε he=>inside ⟨mem_ball.mpr (by simpa only [Real.dist_eq,sub_zero,abs_of_pos he.1] using he.2),he.1⟩⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_smooth_spatial_Gram_on_a_genuine_moving_end_roof_inherits_the_actual_zero_plane_horizon_model_with_every_subcritical_jet
