import C30RTod6TheOrdinarySpatialIncrementsOfTheActualUniformlyBoundedGraphJetsRecoverTheTrueSubcriticalPowerOfEveryFixedCoordinateWord
import Mathlib.Analysis.Calculus.ContDiff.Bounds
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

/-- On a smaller ball the cutoff is identically one, including all of its
germs.  The same cutoff works for every scale and order.  No regularity
of the original family away from its genuine physical ball, or with
respect to its scale parameter, is assumed. -/
theorem c30rTod6_each_fixed_order_of_a_true_end_observable_inherits_the_subcritical_value_rate_with_only_order_dependent_eventual_jet_bounds
 {T:Type*}(l:Filter T)(ε:T→ℝ)(u:T→V→ℝ)(z:V)(r R γ σ:ℝ)(rp:0<r)(rR:r<R)(sg:σ<γ)
 (sm:∀t,ContDiffOn ℝ ∞ (u t) (ball z R))(small:∀ᶠt in l,ε t∈Ioc (0:ℝ) 1)
 (height:∃B≥0,∀ᶠt in l,∀x∈ball z R,|u t x|≤B*(ε t)^γ)
 (bounded:∀K:Set V,IsCompact K→K⊆ball z R→∀j:ℕ,∃C≥0,∀ᶠt in l,∀x∈K,‖iteratedFDeriv ℝ j (u t) x‖≤C)
 (n:ℕ):∃C≥0,∀ᶠt in l,∀x∈closedBall z r,‖iteratedFDeriv ℝ n (u t) x‖≤C*(ε t)^σ:=by
 classical
 let a:=(r+R)/2
 have ra:r<a:=by dsimp [a];linarith only [rR]
 have aR:a<R:=by dsimp [a];linarith only [rR]
 let χ:ContDiffBump z:=⟨a,(a+R)/2,rp.trans ra,by linarith only [aR]⟩
 let K:=tsupport (χ:V→ℝ)
 have kc:IsCompact K:=χ.hasCompactSupport
 have sub:K⊆ball z R:=by
   change tsupport (χ:V→ℝ)⊆_
   rw [χ.tsupport_eq]
   exact closedBall_subset_ball (by change (a+R)/2<R;linarith only [aR])
 let U:=fun t x=>χ x*u t x
 have off(t:T)(x:V)(nx:x∉K): U t=ᶠ[𝓝 x] fun _=>0:=
   ((isClosed_tsupport (χ:V→ℝ)).isOpen_compl.eventually_mem nx).mono (fun y hy=>by
    change χ y*u t y=0;rw [image_eq_zero_of_notMem_tsupport hy,zero_mul])
 have Uc(t:T):ContDiff ℝ ∞ (U t):=by
   apply contDiff_iff_contDiffAt.mpr
   intro x
   by_cases hx:x∈K
   · exact χ.contDiff.contDiffAt.mul ((sm t).contDiffAt (isOpen_ball.mem_nhds (sub hx)))
   · exact contDiffAt_const.congr_of_eventuallyEq (off t x hx)
 have cs(t:T):HasCompactSupport (U t):=χ.hasCompactSupport.mul_right
 have H:∃b≥0,∀ᶠt in l,∀x,|U t x|≤b*(ε t)^γ:=by
   obtain ⟨b,bp,h⟩:=height
   refine ⟨b,bp,?_⟩
   filter_upwards [h,small] with t ht pos x
   by_cases hx:x∈K
   · change |χ x*u t x|≤_
     rw [abs_mul,abs_of_nonneg ((χ.nonneg : 0≤χ x))]
     exact ((mul_le_mul_of_nonneg_right ((χ.le_one : χ x≤1)) (abs_nonneg _)).trans_eq (one_mul _)).trans (ht x (sub hx))
   · rw [(off t x hx).eq_of_nhds,abs_zero]
     exact mul_nonneg bp (Real.rpow_nonneg pos.1.le _)
 have boundedχ(j:ℕ):∃C≥0,∀x:V,‖iteratedFDeriv ℝ j (χ:V→ℝ) x‖≤C:=by
   obtain ⟨C,Cp,h⟩:=actualGraph_compact_smooth_real_bound _
    ((χ.contDiff.continuous_iteratedFDeriv (by simp : (j:ℕ∞ω)≤∞)).norm)
    ((χ.hasCompactSupport.iteratedFDeriv j).norm)
   exact ⟨C,Cp,fun x=>by simpa only [abs_of_nonneg (norm_nonneg _)] using h x⟩
 choose D dp dBound using boundedχ
 choose E ep eBound using bounded K kc sub
 have all(n:ℕ):∃C≥0,∀ᶠt in l,∀x,‖iteratedFDeriv ℝ n (U t) x‖≤C:=by
   let W:=∑i∈Finset.range (n+1),(n.choose i:ℝ)*D i*E (n-i)
   have wp:0≤W:=Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (by positivity) (dp _)) (ep _))
   have zc:ContDiff ℝ ∞ (fun _:V=>(0:ℝ)):=contDiff_const
   have zs:HasCompactSupport (fun _:V=>(0:ℝ)):=by
     change IsCompact (closure (Function.support (fun _:V=>(0:ℝ))))
     have e:Function.support (fun _:V=>(0:ℝ))=∅:=by ext y;simp [Function.mem_support]
     rw [e,closure_empty];exact isCompact_empty
   obtain ⟨C,Cp,cb⟩:=actualGraph_compact_smooth_real_bound _
    ((zc.continuous_iteratedFDeriv (by simp : (n:ℕ∞ω)≤∞)).norm) ((zs.iteratedFDeriv n).norm)
   have ready : ∀ᶠ t in l,∀j:Fin (n+1),∀x∈K,‖iteratedFDeriv ℝ (n-j.val) (u t) x‖≤E (n-j.val) :=
     Filter.eventually_all.mpr (fun j => eBound (n-j.val))
   refine ⟨W+C,add_nonneg wp Cp,?_⟩
   filter_upwards [ready] with t good x
   by_cases hx:x∈K
   · have xu:=sub hx
     have pw:=norm_iteratedFDerivWithin_mul_le χ.contDiff.contDiffOn (sm t) isOpen_ball.uniqueDiffOn xu (by simp : (n:ℕ∞ω)≤∞)
     rw [(iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=fun x=>χ x*u t x) n isOpen_ball) xu] at pw
     apply le_trans pw
     apply le_trans _ (le_add_of_nonneg_right Cp : W≤W+C)
     apply Finset.sum_le_sum
     intro i hi
     rw [(iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=(χ:V→ℝ)) i isOpen_ball) xu,
       (iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=u t) (n-i) isOpen_ball) xu]
     exact mul_le_mul (mul_le_mul_of_nonneg_left (dBound i x) (by positivity)) (good ⟨i,Finset.mem_range.mp hi⟩ x hx) (norm_nonneg _) (mul_nonneg (by positivity) (dp i))
   · rw [((off t x hx).iteratedFDeriv ℝ n).eq_of_nhds]
     exact (show ‖iteratedFDeriv ℝ n (fun _:V=>(0:ℝ)) x‖≤C by simpa only [abs_of_nonneg (norm_nonneg _)] using cb x).trans (le_add_of_nonneg_left wp)
 obtain ⟨C,Cp,hC⟩:=c30rTod6_the_actual_uniformly_bounded_spatial_jets_of_a_smooth_localized_graph_give_all_its_original_axis_words_every_strict_subcritical_height_rate l ε U Uc cs γ σ sg small H all n
 refine ⟨(3:ℝ)^n*C,mul_nonneg (by positivity) Cp,?_⟩
 filter_upwards [hC,small] with t ht pos x hx
 have germ:U t=ᶠ[𝓝 x] u t:=
   (isOpen_ball.eventually_mem (closedBall_subset_ball ra hx)).mono (fun y hy=>by change χ y*u t y=u t y;rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul])
 rw [←(germ.iteratedFDeriv ℝ n).eq_of_nhds,mul_assoc]
 apply actualOuter_native_multilinear_norm_paid_by_cartesian_axis_slots n _ (C*(ε t)^σ) (mul_nonneg Cp (Real.rpow_nonneg pos.1.le _))
 intro v
 rw [actualOuter_actual_cartesian_word_reads_multilinear_jet univ isOpen_univ (U t) (Uc t).contDiffOn n v x (mem_univ _),Real.norm_eq_abs]
 exact ht (List.ofFn v) (List.length_ofFn) x
private theorem finiteCommonCompositePriceND
    {A B:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][NormedAddCommGroup B][NormedSpace ℝ B]
    {ι:Type*}(f:B→ℝ)(U:ι→Set A)(K:ι→Set A)(V₁ T:Set B)
    (o:∀e,IsOpen (U e))(sub:∀e,K e⊆U e)(vo:IsOpen V₁)(tc:IsCompact T)(tv:T⊆V₁)
    (sm:ContDiffOn ℝ ∞ f V₁)(F:ι→A→B)(fs:∀e,ContDiffOn ℝ ∞ (F e) (U e))
    (maps:∀e,MapsTo (F e) (U e) V₁)(toK:∀e,MapsTo (F e) (K e) T)(n:ℕ)
    (price:∃D≥1,∀e x,x∈K e→∀j:ℕ,j≤n→‖iteratedFDeriv ℝ j (F e) x‖≤D):
    ∃C≥0,∀e x,x∈K e→‖iteratedFDeriv ℝ n (f∘F e) x‖≤C:=by
  obtain ⟨D,D1,dp⟩:=price
  have cx(j:Fin (n+1)):∃c≥0,∀x∈T,‖iteratedFDeriv ℝ j.val f x‖≤c:=by
    have cont:=((ContinuousOn.continuousOn_iteratedFDeriv sm vo (by simp : (j.val:ℕ∞ω)≤∞)).norm).mono tv
    obtain ⟨c,cb⟩:=tc.bddAbove_image cont
    exact ⟨max 0 c,le_max_left _ _,fun x hx=>(cb (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩
  choose c cp bd using cx
  let C:=∑j,c j
  have c0:0≤C:=Finset.sum_nonneg (fun j _=>cp j)
  refine ⟨(n.factorial:ℝ)*C*D^n,by positivity,?_⟩
  intro e x hx
  have xu:=sub e hx
  have fc:ContDiffOn ℝ ∞ (f∘F e) (U e):=sm.comp (fs e) (maps e)
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv (o e).uniqueDiffOn ((fc.contDiffAt ((o e).mem_nhds xu)).of_le (by simp)) xu]
  apply norm_iteratedFDerivWithin_comp_le sm (fs e) (by simp) vo.uniqueDiffOn (o e).uniqueDiffOn (maps e) xu
  · intro a ha
    rw [iteratedFDerivWithin_eq_iteratedFDeriv vo.uniqueDiffOn ((sm.contDiffAt (vo.mem_nhds (maps e xu))).of_le (by simp)) (maps e xu)]
    let j:Fin (n+1):=⟨a,Nat.lt_succ_of_le ha⟩
    exact (bd j (F e x) (toK e hx)).trans (Finset.single_le_sum (fun j _=>cp j) (Finset.mem_univ j))
  · intro j jl jn
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (o e).uniqueDiffOn (((fs e).contDiffAt ((o e).mem_nhds xu)).of_le (by simp)) xu]
    exact (dp e x hx j jn).trans (by simpa only [pow_one] using (pow_le_pow_right₀ D1 jl))


/-- On a compact physical primitive range, the full derivative prices for a
smooth readout may be taken order by order. No scale works simultaneously
for infinitely many derivative bounds in this statement. -/
private theorem finiteEventuallyComposite6
    {T X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (l:Filter T)(f:X→ℝ)(U K:Set V)(O C:Set X)
    (uo:IsOpen U)(ku:K⊆U)(oo:IsOpen O)(cc:IsCompact C)(co:C⊆O)
    (fs:ContDiffOn ℝ ∞ f O)(p:T→V→X)(ps:∀t,ContDiffOn ℝ ∞ (p t) U)
    (po:∀t,MapsTo (p t) U O)(pc:∀t,MapsTo (p t) K C)
    (bp:∀j:ℕ,∃D≥0,∀ᶠt in l,∀x∈K,‖iteratedFDeriv ℝ j (p t) x‖≤D)
    (n:ℕ):∃D≥0,∀ᶠt in l,∀x∈K,‖iteratedFDeriv ℝ n (f∘p t) x‖≤D := by
  classical
  choose d d0 db using bp
  let D:=max 1 (∑i:Fin (n+1),d i)
  have D1 : (1:ℝ)≤D := le_max_left _ _
  let good(p₀:T):Prop:=∀j:Fin (n+1),∀x∈K,‖iteratedFDeriv ℝ j.val (p p₀) x‖≤D
  have ticks:∀ᶠ t in l,good t:=by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [db j.val] with t ht x hx
    exact (ht x hx).trans ((Finset.single_le_sum (fun i _=>d0 (i:Fin (n+1)).val) (Finset.mem_univ j)).trans (le_max_right _ _))
  let T₀:Type _ := {t:T // good t}
  obtain ⟨D',dp,bound⟩:=finiteCommonCompositePriceND f (fun _:T₀=>U) (fun _=>K) O C
    (fun _=>uo) (fun _=>ku) oo cc co fs (fun t=>p t.val) (fun t=>ps t.val)
    (fun t=>po t.val) (fun t=>pc t.val) n ⟨D,D1,fun t x hx j jn=>t.property ⟨j,Nat.lt_succ_of_le jn⟩ x hx⟩
  exact ⟨D',dp,ticks.mono (fun t ht=>bound (⟨t,ht⟩:T₀))⟩

/-- All spatial derivatives of a measured scalar error on a genuine end
annulus have its true interior subcritical rate. The outer readout may for
example be the difference of two original Gram slots, a signed physical
lapse, or the difference of their readings in the actual and limit fields. -/
theorem c30rTod6_the_smooth_real_read_of_a_single_compact_physical_primitive_book_keeps_each_strict_subcritical_rate_in_every_spatial_derivative
    {T X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (l:Filter T)(ε:T→ℝ)(f:X→ℝ)(p:T→V→X)(O C:Set X)(oo:IsOpen O)(cc:IsCompact C)(co:C⊆O)
    (fs:ContDiffOn ℝ ∞ f O)(z:V)(r R γ σ:ℝ)(rp:0<r)(rR:r<R)(sg:σ<γ)
    (ps:∀t,ContDiffOn ℝ ∞ (p t) (ball z R))(pc:∀t,MapsTo (p t) (ball z R) C)
    (small:∀ᶠ t in l,ε t∈Ioc (0:ℝ) 1)
    (value:∃A≥0,∀ᶠt in l,∀x∈ball z R,|f (p t x)|≤A*(ε t)^γ)
    (jets:∀K:Set V,IsCompact K→K⊆ball z R→∀j:ℕ,∃D≥0,∀ᶠt in l,∀x∈K,
      ‖iteratedFDeriv ℝ j (p t) x‖≤D)
    (n:ℕ):∃A≥0,∀ᶠt in l,∀x∈closedBall z r,‖iteratedFDeriv ℝ n (f∘p t) x‖≤A*(ε t)^σ := by
  have maps(t:T):MapsTo (p t) (ball z R) O:=fun _ hx=>co (pc t hx)
  refine c30rTod6_each_fixed_order_of_a_true_end_observable_inherits_the_subcritical_value_rate_with_only_order_dependent_eventual_jet_bounds l ε _ z r R γ σ rp rR sg
    (fun t=>fs.comp (ps t) (maps t)) small value ?_ n
  intro K kC ku j
  exact finiteEventuallyComposite6 l f (ball z R) K O C isOpen_ball ku oo cc co fs p ps maps
    (fun t _ hx=>pc t (ku hx)) (jets K kC ku) j

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_each_fixed_order_of_a_true_end_observable_inherits_the_subcritical_value_rate_with_only_order_dependent_eventual_jet_bounds

#print axioms EMClassification.Tod4.c30rTod6_the_smooth_real_read_of_a_single_compact_physical_primitive_book_keeps_each_strict_subcritical_rate_in_every_spatial_derivative
