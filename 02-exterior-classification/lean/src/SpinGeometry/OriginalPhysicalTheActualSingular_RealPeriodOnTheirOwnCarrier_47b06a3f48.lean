import C30RSeatSpin.OriginalTruncatedCoreModTwoOrdinaryPairChain
import Mathlib.LinearAlgebra.FreeModule.PID

/-! A vanishing first singular mod-two group on the actual angle carrier
eliminates a finitely generated subgroup of real periods. The values
are taken on its own based closed edges. In each integer basis coordinate,
reduction modulo two gives an actual singular one-cocycle, so it vanishes
on the boundary of the very same continuous two-chain. No sphere
identification, fundamental group finite presentation, or simplicial
replacement of the physical angular surface is used. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

private theorem angular_mod_two_cocycle_on_the_actual_native_boundary
    (a : C(NativeSimplex 1,X)→ZMod 2)
    (tri : ∀ z : C(NativeSimplex 2,X),a (z.comp (singularTriangleFace 2))+
      a (z.comp (singularTriangleFace 0))=a (z.comp (singularTriangleFace 1)))
    (filled : ∀ z : NativeChain X 1,nativeDel1 X z=0→∃v : NativeChain X 2,nativeDel2 X v=z)
    (s : C(NativeSimplex 1,X)) (closed : s (StdSimplex.single 1)=s (StdSimplex.single 0)) :
    a s=0 := by
  let L : NativeChain X 1 →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.lsum (ZMod 2) (fun s=>LinearMap.toSpanSingleton (ZMod 2) _ (a s))
  have row (t : C(NativeSimplex 1,X)) : L (nativeGenerator t)=a t := by
    change (Finsupp.lsum (ZMod 2) (fun q : C(NativeSimplex 1,X)=>
      LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (a q))) (Finsupp.single t 1)=a t
    rw [Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]
  have van : L.comp (nativeDel2 X)=0 := by
    apply Finsupp.lhom_ext
    intro t r
    have basis : Finsupp.single t r=r • nativeGenerator t := by
      simp [nativeGenerator,Finsupp.smul_single]
    have eval : (L.comp (nativeDel2 X)) (nativeGenerator t)=0 := by
      rw [LinearMap.comp_apply,nativeDel2_on_pointed_simplex,map_sub,map_add,row,row,row,tri,sub_self]
    rw [basis,map_smul,eval,smul_zero,LinearMap.zero_apply]
  have loop : nativeDel1 X (nativeGenerator s)=0 := by
    rw [nativeDel1_on_pointed_simplex,closed,sub_self]
  obtain ⟨v,hv⟩ := filled _ loop
  rw [←row s,←hv]
  exact LinearMap.congr_fun van v

theorem the_same_filled_angular_singular_edges_force_the_whole_finitely_generated_group_of_actual_real_periods_to_vanish
    (P : AddSubgroup ℝ) [Module.Finite ℤ P]
    (nativePeriod : C(NativeSimplex 1,X)→P)
    (tri : ∀ z : C(NativeSimplex 2,X),nativePeriod (z.comp (singularTriangleFace 2))+
      nativePeriod (z.comp (singularTriangleFace 0))=nativePeriod (z.comp (singularTriangleFace 1)))
    (filled : ∀ z : NativeChain X 1,nativeDel1 X z=0→∃v : NativeChain X 2,nativeDel2 X v=z)
    (onto : ∀ c : P,∃ s : C(NativeSimplex 1,X),
      s (StdSimplex.single 1)=s (StdSimplex.single 0) ∧ nativePeriod s=c) :
    ∀ c : P,c=0 := by
  classical
  let B := Module.Free.chooseBasis ℤ P
  have no (i : Module.Free.ChooseBasisIndex ℤ P) : False := by
    let a (s : C(NativeSimplex 1,X)) : ZMod 2 := (B.repr (nativePeriod s) i : ℤ)
    have coc (z : C(NativeSimplex 2,X)) : a (z.comp (singularTriangleFace 2))+
        a (z.comp (singularTriangleFace 0))=a (z.comp (singularTriangleFace 1)) := by
      have eq := congrArg (fun p:P=>B.repr p i) (tri z)
      simp only [map_add,Finsupp.add_apply] at eq
      simp only [a,←Int.cast_add,eq]
    obtain ⟨s,close,p⟩ := onto (B i)
    have contradiction := angular_mod_two_cocycle_on_the_actual_native_boundary a coc filled s close
    have one : a s=1 := by
      simp [a,p]
    rw [one] at contradiction
    exact one_ne_zero contradiction
  intro c
  apply B.repr.injective
  ext i
  exact (no i).elim

#print axioms the_same_filled_angular_singular_edges_force_the_whole_finitely_generated_group_of_actual_real_periods_to_vanish
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
