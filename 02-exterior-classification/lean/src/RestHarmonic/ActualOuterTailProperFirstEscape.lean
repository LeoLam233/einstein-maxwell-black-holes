import integration_tod3.RestActualOuterTailNoFirstReach
import integration_tod3.RestActualNoInnerProperRadius

/-! An ambient normal-box geodesic can be used directly to exclude a
boundary point. Only its proper clock control on internal prefixes and
the Euclidean-radius control on the true asymptotic tail are needed.
In particular no geodesic completeness of the original graph or DOC
is used as an extra premise in the logical step. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_tail_proper_control_of_ambient_prefix
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (E : Set X) (Eo : IsOpen E) (b : ℝ→X) (bc : ContinuousOn b (Icc 0 1))
    (b0 : b 0∈E) (clock radial : X→ℝ) (R c d : ℝ)
    (c0 : 0≤c) (d0 : 0≤d)
    (Kc : IsCompact (E ∩ {x | |clock x-clock (b 0)|≤c ∧ radial x≤max (radial (b 0)) R+d}))
    (pre : ∀ t∈Icc (0:ℝ) 1,MapsTo b (Icc 0 t) E→
      (∀ s∈Icc 0 t,∃ ξ,HasDerivAt (clock ∘ b) ξ s ∧ |ξ|≤c) ∧
      ContinuousOn (radial ∘ b) (Icc 0 t) ∧
      (∀ s∈Ioo 0 t,R<radial (b s)→∃ ξ,HasDerivAt (radial ∘ b) ξ s ∧ |ξ|≤d)) :
    MapsTo b (Icc (0:ℝ) 1) E := by
  by_contra no
  let I := Icc (0:ℝ) 1
  let T := I ∩ b ⁻¹' Eᶜ
  have TC : IsClosed T := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    by_cases h : s∈I
    · have H : b s∈E := by
        by_contra nh
        exact hs ⟨h,nh⟩
      have P : ∀ᶠ t in 𝓝[I] s,b t∈E := (bc s h).eventually (Eo.mem_nhds H)
      rw [eventually_nhdsWithin_iff] at P
      exact P.mono (fun t ht Q=>Q.2 (ht Q.1))
    · have P : ∀ᶠ t in 𝓝 s,t∉I := isClosed_Icc.isOpen_compl.mem_nhds h
      exact P.mono (fun t ht Q=>ht Q.1)
  have TK : IsCompact T := isCompact_Icc.of_isClosed_subset TC (fun _ h=>h.1)
  have T0 : T.Nonempty := by
    by_contra h
    exact no (fun t ht=>by by_contra hE; exact h ⟨t,ht,hE⟩)
  obtain ⟨s,hs,S⟩ := TK.exists_isMinOn (f:=id) T0 continuous_id.continuousOn
  have hs0 : 0<s := lt_of_le_of_ne hs.1.1 (fun H=>hs.2 (H ▸ b0))
  let K := E ∩ {x | |clock x-clock (b 0)|≤c ∧ radial x≤max (radial (b 0)) R+d}
  have into (t : ℝ) (ht : t∈Ico 0 s) : b t∈K := by
    have J : MapsTo b (Icc 0 t) E := by
      intro r hr
      by_contra h
      have rT : r∈T := ⟨⟨hr.1,hr.2.trans (ht.2.le.trans hs.1.2)⟩,h⟩
      exact not_le_of_gt (hr.2.trans_lt ht.2) (S rT)
    have tI : t∈I := ⟨ht.1,ht.2.le.trans hs.1.2⟩
    have Q := pre t tI J
    have A := rest_mass_actual_lipschitz_scalar_on_closed_prefix (clock ∘ b) c t ht.1 Q.1
    have B := rest_mass_actual_outer_tail_derivative_bounds_whole_prefix_radius (radial ∘ b)
      t R d ht.1 d0 Q.2.1 Q.2.2
    have Ac : c*t≤c := by simpa only [mul_one] using (mul_le_mul_of_nonneg_left tI.2 c0)
    have Bd : d*t≤d := by simpa only [mul_one] using (mul_le_mul_of_nonneg_left tI.2 d0)
    exact ⟨J ⟨ht.1,le_rfl⟩,A.trans Ac,B.trans (add_le_add le_rfl Bd)⟩
  have scl : s∈closure (Ico (0:ℝ) s) := by
    rw [closure_Ico hs0.ne]
    exact ⟨hs0.le,le_rfl⟩
  let _ : NeBot (𝓝[Ico (0:ℝ) s] s) := mem_closure_iff_nhdsWithin_neBot.mp scl
  have bd : Tendsto b (𝓝[Ico (0:ℝ) s] s) (𝓝 (b s)) :=
    ((bc s hs.1).mono (fun _ ht=>⟨ht.1,ht.2.le.trans hs.1.2⟩)).tendsto
  have V : ∀ᶠ t in 𝓝[Ico (0:ℝ) s] s,t∈Ico 0 s := self_mem_nhdsWithin
  have kb : b s∈K := Kc.isClosed.mem_of_tendsto bd (V.mono into)
  exact hs.2 kb.1

theorem rest_mass_actual_stationary_product_upper_radius_compact
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (embed : ℝ×Y→X) (EC : Continuous embed) (clock radial : X→ℝ) (ρ : Y→ℝ)
    (ρK : ∀ t,IsCompact {y | ρ y≤t})
    (timeRead : ∀ t y,clock (embed (t,y))=t)
    (radRead : ∀ t y,radial (embed (t,y))=ρ y)
    (a c d : ℝ) :
    IsCompact (range embed ∩ {x | |clock x-a|≤c ∧ radial x≤d}) := by
  let P := Icc (a-c) (a+c) ×ˢ {y : Y | ρ y≤d}
  have Pc : IsCompact P := isCompact_Icc.prod (ρK d)
  have R : range embed ∩ {x | |clock x-a|≤c ∧ radial x≤d}=embed '' P := by
    ext x
    constructor
    · rintro ⟨⟨⟨t,y⟩,rfl⟩,J⟩
      change |clock (embed (t,y))-a|≤c ∧ radial (embed (t,y))≤d at J
      rw [timeRead,radRead] at J
      have h := abs_le.mp J.1
      exact ⟨(t,y),⟨⟨by linarith only [h.1],by linarith only [h.2]⟩,J.2⟩,rfl⟩
    · rintro ⟨⟨t,y⟩,h,rfl⟩
      refine ⟨⟨(t,y),rfl⟩,?_⟩
      change |clock (embed (t,y))-a|≤c ∧ radial (embed (t,y))≤d
      rw [timeRead,radRead]
      exact ⟨abs_le.mpr ⟨by linarith only [h.1.1],by linarith only [h.1.2]⟩,h.2⟩
  rw [R]
  exact Pc.image EC

#print axioms rest_mass_actual_tail_proper_control_of_ambient_prefix
#print axioms rest_mass_actual_stationary_product_upper_radius_compact
end
end EMClassification.Tod3.RestHarmonic
