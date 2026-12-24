import TOD4_GRAPH_ACTUAL_NATIVE_MULTILINEAR_PRICE_FROM_CARTESIAN_WORDS_R4
import TOD4_SCHAUDER_ACTUAL_INTERPOLATION_R2
import C30RTod6TheOriginalSubcriticalHeightAndUniformHighJetsPayEveryFixedDerivativeRateWithoutAnyEstimateOnADerivativeInTheScaleParameter
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

private theorem oneTrueWordMP (O:Set V)(o:IsOpen O)(u:V→ℝ)(us:ContDiffOn ℝ ∞ u O)(I:List Ix3)(x:V)(hx:x∈O):
 |actualGraphIteratedAxisDerivative I u x|≤‖iteratedFDeriv ℝ I.length u x‖:=by
 let a:=I.get
 have read:=actualOuter_actual_cartesian_word_reads_multilinear_jet O o u us I.length a x hx
 have same:List.ofFn a=I:=List.ofFn_get I
 rw [same] at read
 have paid:=(iteratedFDeriv ℝ I.length u x).le_opNorm (fun j=>endUnitAxis (a j))
 simpa only [read,Real.norm_eq_abs,horizon_appendix_endUnitAxis_norm,Finset.prod_const_one,mul_one] using paid

private def actualWordValuesMP (u:V→ℝ)(k:ℕ):Set ℝ:=
  {a|∃I:List Ix3,I.length=k ∧ ∃x:V,a=|actualGraphIteratedAxisDerivative I u x|}

private theorem ownWordNonemptyMP (u:V→ℝ)(k:ℕ):(actualWordValuesMP u k).Nonempty:=
  ⟨_,List.replicate k (0:Ix3),by simp,0,rfl⟩

/-- Ordinary line increments on one single compactly supported extension,
with finite orders taken in their original Cartesian axes. The functions
need no regularity in the scale parameter; smallness in height and the
bounded high jets are charged at their own eventual thresholds. -/
theorem c30rTod6_the_actual_uniformly_bounded_spatial_jets_of_a_smooth_localized_graph_give_all_its_original_axis_words_every_strict_subcritical_height_rate
 {T:Type*}(l:Filter T)(ε:T→ℝ)(u:T→V→ℝ)(sm:∀t,ContDiff ℝ ∞ (u t))(cs:∀t,HasCompactSupport (u t))
 (γ σ:ℝ)(sg:σ<γ)(small:∀ᶠt in l,ε t∈Ioc (0:ℝ) 1)
 (height:∃B≥0,∀ᶠt in l,∀x,|u t x|≤B*(ε t)^γ)
 (bounded:∀k:ℕ,∃B≥0,∀ᶠt in l,∀x:V,‖iteratedFDeriv ℝ k (u t) x‖≤B)
 (j:ℕ):
 ∃C≥0,∀ᶠt in l,∀I:List Ix3,I.length=j→∀x:V,|actualGraphIteratedAxisDerivative I (u t) x|≤C*(ε t)^σ:=by
 classical
 let M:=fun t k=>sSup (actualWordValuesMP (u t) k)
 have bdd(t:T)(k:ℕ):BddAbove (actualWordValuesMP (u t) k):=by
   have ct:Continuous (fun x=>‖iteratedFDeriv ℝ k (u t) x‖):=((sm t).continuous_iteratedFDeriv (by simp)).norm
   have ck:HasCompactSupport (fun x=>‖iteratedFDeriv ℝ k (u t) x‖):=((cs t).iteratedFDeriv k).norm
   obtain ⟨b,_,p⟩:=actualGraph_compact_smooth_real_bound _ ct ck
   refine ⟨b,?_⟩
   rintro _ ⟨I,hi,x,rfl⟩
   exact (oneTrueWordMP univ isOpen_univ _ (sm t).contDiffOn I x (mem_univ _)).trans (by rw [hi]; simpa only [abs_of_nonneg (norm_nonneg _)] using p x)
 have read(t:T)(I:List Ix3)(x:V):|actualGraphIteratedAxisDerivative I (u t) x|≤M t I.length:=
   le_csSup (bdd t I.length) ⟨I,rfl,x,rfl⟩
 have nonneg(t:T)(k:ℕ):0≤M t k:=by
   have p:=read t (List.replicate k (0:Ix3)) 0
   simpa only [List.length_replicate] using (abs_nonneg _).trans p
 have h₀:∃b≥0,∀ᶠt in l,M t 0≤b*(ε t)^γ:=by
   obtain ⟨b,bp,h⟩:=height;refine ⟨b,bp,?_⟩
   filter_upwards [h] with t ht
   apply csSup_le (ownWordNonemptyMP _ _)
   rintro _ ⟨I,hi,x,rfl⟩
   have eq:I=[]:=List.length_eq_zero_iff.mp hi
   subst I;exact ht x
 have hh(k:ℕ):∃b≥0,∀ᶠt in l,M t k≤b:=by
   obtain ⟨b,bp,h⟩:=bounded k;refine ⟨b,bp,?_⟩
   filter_upwards [h] with t ht
   apply csSup_le (ownWordNonemptyMP _ _)
   rintro _ ⟨I,hi,x,rfl⟩
   exact (oneTrueWordMP univ isOpen_univ _ (sm t).contDiffOn I x (mem_univ _)).trans (hi ▸ ht x)
 have inc(t:T)(k:ℕ)(a:ℝ)(ap:0<a):a*M t (k+1)≤2*M t k+3*a^2*M t (k+2):=by
   have h:M t (k+1)≤2*M t k/a+3*M t (k+2)*a:=by
     apply csSup_le (ownWordNonemptyMP _ _)
     rintro _ ⟨I,eq,x,rfl⟩
     cases I with
     | nil=>simp at eq
     | cons i I=>
       have hi:I.length=k:=Nat.succ.inj eq
       let v:=actualGraphIteratedAxisDerivative I (u t)
       let Ω:Opens V:=⟨ball x (a+1),isOpen_ball⟩
       have ws(K:List Ix3):ContDiff ℝ ∞ (actualGraphIteratedAxisDerivative K (u t)):=by
         induction K with
         | nil=>exact sm t
         | cons j tail ih=>exact graphDir_smooth _ (endUnitAxis j) ih
       have vc:ContDiffOn ℝ 2 v Ω:=((ws I).of_le (by simp)).contDiffOn
       apply actualGraph_slope_increment_price_from_original_sup x 0 (a+1) a (M t k) (M t (k+2)) ap (by linarith)
          v vc (nonneg t (k+2)) (fun y _=>by simpa only [hi] using read t I y) ?_ x (mem_closedBall_self le_rfl) i
       intro y _ b c
       have q:=read t (b::c::I) y
       have ln:(b::c::I).length=k+2:=by simp [hi,Nat.add_assoc]
       rw [ln] at q
       exact (show graphCoreHessian v y b c=actualGraphIteratedAxisDerivative (b::c::I) (u t) y from rfl) ▸ q
   calc
     a*M t (k+1)≤a*(2*M t k/a+3*M t (k+2)*a):=mul_le_mul_of_nonneg_left h ap.le
     _=2*M t k+3*a^2*M t (k+2):=by field_simp [ap.ne'] <;> ring
 obtain ⟨C,Cp,price⟩:=c30rTod6_each_original_spatial_derivative_with_uniformly_bounded_high_jets_keeps_every_rate_strictly_below_the_actual_height_rate
   l ε M j σ γ sg small h₀ hh (Eventually.of_forall (fun t=>⟨nonneg t,inc t⟩))
 refine ⟨C,Cp,?_⟩
 filter_upwards [price] with t ht I hi x
 exact (read t I x).trans (hi ▸ ht)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_uniformly_bounded_spatial_jets_of_a_smooth_localized_graph_give_all_its_original_axis_words_every_strict_subcritical_height_rate
