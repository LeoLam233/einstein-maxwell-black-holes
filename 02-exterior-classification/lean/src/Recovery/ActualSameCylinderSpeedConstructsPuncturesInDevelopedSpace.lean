import integration_tod3.RecoveryActualInnerUniformLimit
import integration_tod3.RecoveryActualPuncturedHomeomorphism
import integration_tod3.RecoveryActualCylindersAllPunctures

/-! The limit point of each original cylindrical end is obtained
from actual radial and tangential speeds. Their pairwise distinction
and the global univalent development are conclusions, not endpoint
conditions. The sole outside estimate is made in its ADM marking. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Topology
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem actual_recovery_same_cylinders_construct_distinct_developed_centers
    {B Ω ι : Type*} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω] [Fintype ι]
    (Y : B→SpaceModel) (Yl : IsLocalHomeomorph Y)
    (cyl : ι→ℝ×Ω→B) (height : ι→B→ℝ) (start : ι→ℝ)
    (cont : ∀ i,ContinuousOn (cyl i) (Ici (start i) ×ˢ (univ : Set Ω)))
    (ht : ∀ i s,s≥start i→∀ z,height i (cyl i (s,z))=s)
    (tailOpen : ∀ i s,s≥start i→IsOpen (actualRecoveryTail (cyl i) s))
    (sideOpen : ∀ i s,s≥start i→IsOpen (actualRecoveryTail (cyl i) s ∪ actualRecoveryTransverseCut (cyl i) s)ᶜ)
    (sep : ∀ i j,i≠j→∀ s t,s≥start i→t≥start j→Disjoint (actualRecoveryTail (cyl i) s) (actualRecoveryTail (cyl j) t))
    (v : ι→Ω) (d : ι→ℝ→SpaceModel) (C K σ : ι→ℝ)
    (cc : ∀i,0≤C i) (kc : ∀i,0≤K i) (sc : ∀i,0<σ i)
    (dc : ∀i,ContinuousOn (d i) (Ici (start i)))
    (df : ∀i s,s≥start i→HasDerivAt (fun t=>Y (cyl i (t,v i))) (d i s) s)
    (rad : ∀i s,s≥start i→‖d i s‖≤C i*Real.exp ((-σ i)*s))
    (ang : ∀i s,s≥start i→∀z,‖Y (cyl i (s,z))-Y (cyl i (s,v i))‖≤K i*Real.exp ((-σ i)*s))
    (outer : SpaceModel→B) (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (R B₀ : ℝ) (B0 : 0≤B₀)
    (core : ∀ n:ℕ,IsCompact ((⋃ i,actualRecoveryTail (cyl i) (start i+(n:ℝ))) ∪ actualWrittenOuterTail outer R n)ᶜ)
    (err : ∀ x,R<‖x‖→‖Y (outer x)-A x‖≤B₀)
    (od : ∀ x,R<‖x‖→DifferentiableAt ℝ (Y ∘ outer) x)
    (oe : ∀ x,R<‖x‖→‖fderiv ℝ (Y ∘ outer) x-A.toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ)) :
    ∃ P : ι→SpaceModel,Function.Injective P ∧
      (∀ i s,s≥start i→∀z,‖Y (cyl i (s,z))-P i‖≤(K i+C i/σ i)*Real.exp ((-σ i)*s)) ∧
      ∃ E : B≃ₜEndAvoid P,∀ q,(E q).val=Y q := by
  classical
  choose P price lim using fun i=>actual_recovery_same_inner_end_uniform_point
    Y (fun s z=>cyl i (s,z)) (v i) (d i) (start i) (C i) (K i) (σ i)
    (cc i) (kc i) (sc i) (dc i) (df i) (rad i) (ang i)
  let T := fun i (n:ℕ)=>actualRecoveryTail (cyl i) (start i+(n:ℝ))
  have anti (i:ι) : Antitone (T i) := by
    intro n m h q
    rintro ⟨⟨t,z⟩,⟨ht',_⟩,rfl⟩
    refine ⟨(t,z),⟨?_,trivial⟩,rfl⟩
    have hn : (n:ℝ)≤m := Nat.cast_le.mpr h
    change start i+(n:ℝ)<t
    linarith only [hn,show start i+(m:ℝ)<t from ht']
  have ltend (i:ι) (V:Set SpaceModel) (hV:V∈𝓝 (P i)) : ∃ n,∀ q∈T i n,Y q∈V := by
    obtain ⟨S,_,hs⟩ := lim i V hV
    obtain ⟨n,hn⟩ := exists_nat_gt (S-start i)
    refine ⟨n,?_⟩
    rintro _ ⟨⟨t,z⟩,⟨h,_⟩,rfl⟩
    exact hs t (by linarith only [hn,show start i+(n:ℝ)<t from h]) z
  obtain ⟨E,read⟩ := actual_recovery_cut_homeomorph_from_real_ends Y Yl P T anti ltend outer A R B₀ B0 core err od oe
  obtain ⟨inj,F,r⟩ := actual_recovery_development_cylinder_global Y Yl P E read cyl height start cont ht tailOpen sideOpen sep
    (fun i V hV=>by obtain ⟨S,_,hs⟩:=lim i V hV; exact ⟨S,hs⟩)
  exact ⟨P,inj,price,F,r⟩

#print axioms actual_recovery_same_cylinders_construct_distinct_developed_centers
end
end EMClassification.Tod3.Recovery