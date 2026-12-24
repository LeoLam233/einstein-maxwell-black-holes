import TOD2_REALIZATION_ACTUAL_ABSOLUTE_CLOCK_CAUSAL_WORD_JOIN_R3
import TOD2_REALIZATION_ACTUAL_CAUSAL_AFFINE_CUT_OWN_ROOM_R2

namespace EMClassification
open Set Filter Function Metric
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [MetricSpace M] [ChartedSpace SpaceTimeModel M]

/-- This exact clock estimate ranges over original physical causal
pieces, rather than a surrogate relation. The two model computations
supply it by the same metric square and ordinary coordinate chain. -/
def ActualPhysicalClockGeometry (g:MetricField M) (V:(x:M)→TVec x) (D:Set M)
    (T:D→ℝ) (K:ℝ) : Prop :=
  ∀ c:ℝ→M,∀ mapC:MapsTo c (Icc (0:ℝ) 1) D,
    ContinuousOn c (Icc (0:ℝ) 1)→
    (∀t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel c t ∧ FutureCausal g V (c t) (velocity c t))→
    let p := fun t:Icc (0:ℝ) 1=> (⟨c t.val,mapC t.property⟩:D)
    let h := T ∘ p
    Continuous h ∧ StrictMono h ∧
    ∀s t:Icc (0:ℝ) 1,s≤t→dist (p s) (p t)≤K*(h t-h s)

theorem actual_same_physical_clock_geometry_builds_word
    (g:MetricField M) (V:(x:M)→TVec x) (D:Set M) (T:D→ℝ) (K:ℝ) (K0:0≤K)
    (Clock:ActualPhysicalClockGeometry g V D T K) :
    ∀ x y:D, CausalIn g V D x y→Nonempty (ActualNativeClockedCausalWord g V D T K x y) := by
  have piece (x y:D) (J:CausalPieceIn g V D x y) :
      Nonempty (ActualNativeClockedCausalWord g V D T K x y) := by
    obtain ⟨c,c0,c1,Map,C,Djet⟩ := J
    let I:=Icc (0:ℝ) 1
    let p := fun t:I=>(⟨c t.val,Map t.property⟩:D)
    let h := T ∘ p
    let v0:I:=⟨0,le_rfl,zero_le_one⟩
    let v1:I:=⟨1,zero_le_one,le_rfl⟩
    have p0 : p v0=x := Subtype.ext c0
    have p1 : p v1=y := Subtype.ext c1
    obtain ⟨Hc,Hs,HL⟩ := Clock c Map C Djet
    change Continuous h at Hc
    change StrictMono h at Hs
    have price (s t:I) (S:s≤t) : dist (p s) (p t)≤K*(h t-h s) := HL s t S
    have h0 : h v0=T x := congrArg T p0
    have h1 : h v1=T y := congrArg T p1
    have q : T x<T y := h0 ▸ h1 ▸ Hs (show v0<v1 from zero_lt_one)
    let J:=Icc (T x) (T y)
    have F (t:J) : ∃v:I,h v=t.val := by
      let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      have hC : IsPreconnected (univ:Set I) :=
        isPreconnected_univ
      have hP := hC.image h Hc.continuousOn
      have ht : t.val∈h '' (univ:Set I) := by
        apply hP.ordConnected.out (mem_image_of_mem h (mem_univ v0))
          (mem_image_of_mem h (mem_univ v1))
        exact ⟨h0.symm ▸ t.property.1,h1.symm ▸ t.property.2⟩
      obtain ⟨v,_,E⟩ := ht
      exact ⟨v,E⟩
    classical
    let e (t:J) := (F t).choose
    have eh (t:J) : h (e t)=t.val := (F t).choose_spec
    have Mono (s t:J) (st:s.val≤t.val) : e s≤e t := by
      apply Hs.le_iff_le.mp
      rwa [eh,eh]
    have get (u:I) : ∃t:J,e t=u := by
      have l : h v0≤h u := Hs.monotone u.property.1
      have r : h u≤h v1 := Hs.monotone u.property.2
      let t:J:=⟨h u,h0 ▸ l,h1 ▸ r⟩
      exact ⟨t,Hs.injective (eh t)⟩
    let γ := p ∘ e
    have S0 : γ ⟨T x,le_rfl,q.le⟩=x := by
      have E : e ⟨T x,le_rfl,q.le⟩=v0 := Hs.injective ((eh _).trans h0.symm)
      change p (e _) = x
      rw [E,p0]
    have S1 : γ ⟨T y,q.le,le_rfl⟩=y := by
      have E : e ⟨T y,q.le,le_rfl⟩=v1 := Hs.injective ((eh _).trans h1.symm)
      change p (e _) = y
      rw [E,p1]
    refine ⟨⟨q.le,γ,S0,S1,eh,?_ ,?_⟩⟩
    · intro s t st
      have B := price (e s) (e t) (Mono s t st)
      rwa [eh,eh] at B
    · intro s t st N H
      by_cases eST:s=t
      · cases eST
        exact Relation.ReflTransGen.refl
      have ST : s<t := lt_of_le_of_ne st eST
      have esT : e s<e t := by
        have T : h (e s)<h (e t) := by rw [eh,eh];exact ST
        exact Hs.lt_iff_lt.mp T
      have sub (u:ℝ) (U:u∈Icc (e s).val (e t).val) : c u∈N := by
        let v:I:=⟨u,(e s).property.1.trans U.1,U.2.trans (e t).property.2⟩
        obtain ⟨j,Jj⟩ := get v
        have Jf : s.val≤j.val ∧ j.val≤t.val := by
          have L : h (e s)≤h (e j) := Hs.monotone (by rw [Jj];exact U.1)
          have R : h (e j)≤h (e t) := Hs.monotone (by rw [Jj];exact U.2)
          exact ⟨eh s ▸ eh j ▸ L,eh j ▸ eh t ▸ R⟩
        have B := H j Jf
        change c (e j).val∈N at B
        rwa [Jj] at B
      exact Relation.ReflTransGen.single
        (causal_piece_actual_affine_cut_confined_to_its_own_image g V N c
          (e s).property.1 esT (e t).property.2 (fun u U=>sub u U) C Djet)
  intro x y C
  induction C with
  | refl => exact ⟨ActualNativeClockedCausalWord.refl _ K0⟩
  | @tail y z _ J ih =>
      obtain ⟨a⟩:=ih
      obtain ⟨b⟩:=piece y z J
      exact ⟨a.join b⟩

end
end EMClassification
#print axioms EMClassification.actual_same_physical_clock_geometry_builds_word
