import TOD2_REALIZATION_KN_ACTUAL_NATIVE_PRODUCT_COMPACT_CLOCK_SLAB_R2
import TOD2_REALIZATION_ACTUAL_CAUSAL_WORD_TELESCOPES_SLAB_OBSERVABLES

/-! A true KN exterior causal diamond is trapped in one compact BL
time/radial box strictly off the root. The radial barrier is paid
over the actual finite physical word, so an arbitrarily long word
does not amplify the radial gap bound. -/
namespace EMClassification.KNConverse
open Set Function Metric
open scoped Manifold
noncomputable section
set_option autoImplicit false

theorem kn_actual_true_BL_causal_diamond_compact_slab_supply
    (P:Parameters) [ChartedSpace SpaceTimeModel (KNExteriorCarrier P)]
    (g:MetricField (KNExteriorCarrier P)) (V:(x:KNExteriorCarrier P)→TVec x)
    (D:Set (KNExteriorCarrier P))
    (R:∀x:KNExteriorCarrier P,x∈D)
    (P0:∀x y:D,CausalPieceIn g V D x y→x.val.1≤y.val.1)
    (P1:∀x y:D,CausalPieceIn g V D x y→
      y.val.2.1.val-x.val.2.1.val≤y.val.1-x.val.1)
    (P2:∀x y:D,CausalPieceIn g V D x y→
      (-Real.log (y.val.2.1.val-outer P))-(-Real.log (x.val.2.1.val-outer P))≤
        (1/P.M)*(y.val.1-x.val.1)) :
    ∀ x y:D,∃ K:Set D,IsCompact K∧
      ∀ z:D,CausalIn g V D x z→CausalIn g V D z y→z∈K := by
  intro x y
  let T:=fun z:D=>z.val.1
  let r:=fun z:D=>z.val.2.1.val
  let l:=fun z:D=> -Real.log (r z-outer P)
  let B:=T y-T x
  let a:=outer P+Real.exp (Real.log (r x-outer P)-(1/P.M)*B)
  let b:=r x+B
  have ap : outer P<a := by
    dsimp [a]
    linarith only [Real.exp_pos (Real.log (r x-outer P)-(1/P.M)*B)]
  let K0:=knActualNativeClockSlab P (T x) (T y) a b
  have CK0 : IsCompact K0 := kn_actual_true_BL_clock_and_radial_slab_compact P _ _ _ _ ap
  let I : KNExteriorCarrier P→D:=fun z=>⟨z,R z⟩
  have Ic : Continuous I := continuous_id.subtype_mk _
  refine ⟨I '' K0,CK0.image Ic,?_⟩
  intro z X Y
  refine ⟨z.val,?_,Subtype.ext rfl⟩
  have R1 := actual_causal_diamond_is_in_same_clock_scalar_slab g V D T
    (fun _:Unit=>r) (fun _=>1) (fun _=>zero_le_one) P0
    (fun _ a b J=>by simpa only [one_mul] using P1 a b J) x y z X Y
  have R2 := actual_causal_diamond_is_in_same_clock_scalar_slab g V D T
    (fun _:Unit=>l) (fun _=>(1/P.M)) (fun _=>one_div_nonneg.mpr P.mass_pos.le)
    P0 (fun _=>P2) x y z X Y
  refine ⟨R1.1,?_,?_⟩
  · have L := R2.2 ()
    change -Real.log (r z-outer P)≤-Real.log (r x-outer P)+(1/P.M)*B at L
    have E : Real.log (r x-outer P)-(1/P.M)*B≤Real.log (r z-outer P) := by
      linarith only [L]
    have H := Real.exp_le_exp.mpr E
    rw [Real.exp_log (sub_pos.mpr z.val.2.1.property)] at H
    change a≤r z
    dsimp only [a]
    linarith only [H]
  · simpa only [one_mul] using R1.2 ()

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_true_BL_causal_diamond_compact_slab_supply
