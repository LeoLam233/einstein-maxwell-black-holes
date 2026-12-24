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
theorem c30rTod6_local_uniform_spatial_jets_and_a_true_subcritical_height_give_every_frechet_derivative_of_the_same_physical_roof_its_interior_rate
 {T:Type*}(l:Filter T)(ε:T→ℝ)(u:T→V→ℝ)(z:V)(r R γ σ:ℝ)(rp:0<r)(rR:r<R)(sg:σ<γ)
 (sm:∀t,ContDiffOn ℝ ∞ (u t) (ball z R))(small:∀ᶠt in l,ε t∈Ioc (0:ℝ) 1)
 (height:∃B≥0,∀ᶠt in l,∀x∈ball z R,|u t x|≤B*(ε t)^γ)
 (bounded:∀K:Set V,IsCompact K→K⊆ball z R→∀j:ℕ,∃C≥0,∀t x,x∈K→‖iteratedFDeriv ℝ j (u t) x‖≤C)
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
   refine ⟨W+C,add_nonneg wp Cp,Eventually.of_forall ?_⟩
   intro t x
   by_cases hx:x∈K
   · have xu:=sub hx
     have pw:=norm_iteratedFDerivWithin_mul_le χ.contDiff.contDiffOn (sm t) isOpen_ball.uniqueDiffOn xu (by simp : (n:ℕ∞ω)≤∞)
     rw [(iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=fun x=>χ x*u t x) n isOpen_ball) xu] at pw
     apply le_trans pw
     apply le_trans _ (le_add_of_nonneg_right Cp : W≤W+C)
     apply Finset.sum_le_sum
     intro i _
     rw [(iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=(χ:V→ℝ)) i isOpen_ball) xu,
       (iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=u t) (n-i) isOpen_ball) xu]
     exact mul_le_mul (mul_le_mul_of_nonneg_left (dBound i x) (by positivity)) (eBound (n-i) t x hx) (norm_nonneg _) (mul_nonneg (by positivity) (dp i))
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
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_local_uniform_spatial_jets_and_a_true_subcritical_height_give_every_frechet_derivative_of_the_same_physical_roof_its_interior_rate
