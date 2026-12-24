import integration_tod3.RecoveryActualRoundOneOriginalEnd
import integration_tod3.RecoveryActualOuterFibreSeed

/-! One genuine global product and one original inner label, as
opposed to a local model covering. Both properness and exclusion
of points outside the physical far chart come from the original
finite end exhaustion. Only the actual outer affine bound and
derivative perturbation are needed to count a far fibre. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem actual_round_far_reached_in_original_outer_chart
    {M ι : Type*} [TopologicalSpace M] [Fintype ι]
    (Y : M→SpaceModel) (Yc : Continuous Y) (c : SpaceModel)
    (d : ℝ) (d0 : 0≤d) (p N : M→ℝ) (p0 : ∀ x,0<p x) (N0 : ∀ x,0<N x)
    (inv : ∀ x,(p x)^2-(N x)^2=d^2)
    (R : ∀ x,dist (Y x) c=actualRoundLapseRadius d (p x) (N x))
    (T : ι→ℕ→Set M) (O : ℕ→Set M)
    (td : ∀ i,Antitone (T i))
    (core : ∀ n,IsCompact ((⋃ i,T i n)∪O n)ᶜ)
    (lim : ∀ i ε,0<ε→∃ n,∀ x∈T i n,N x<ε)
    (outer : SpaceModel→M) (R₀ Q₀ : ℝ) (n₀ : ℕ)
    (can : ∀ n≥n₀,∀ x∈O n,∃ z,R₀<‖z‖ ∧ x=outer z) :
    ∃ Q≥Q₀,∀ x,Q<‖Y x‖→∃ z,R₀<‖z‖ ∧ x=outer z := by
  classical
  let s := actualRoundLapseScale d
  let ρ := actualRoundInnerRadius d
  have s0 : 0<s := actual_round_lapse_scale_positive d
  choose k hk using fun i=>lim i (s/2) (by positivity)
  let n := max n₀ (Finset.univ.sup k)
  let K := ((⋃ i,T i n)∪O n)ᶜ
  have bound : ∃ C : ℝ,∀ x∈K,‖Y x‖≤C := by
    rcases K.eq_empty_or_nonempty with E|B
    · exact ⟨0,fun x hx=>(show x∈(∅ : Set M) from E ▸ hx).elim⟩
    · obtain ⟨x,_,em⟩ := (core n).exists_isMaxOn (f:=fun x=>‖Y x‖) B Yc.norm.continuousOn
      exact ⟨‖Y x‖,fun y hy=>em hy⟩
  obtain ⟨C,hC⟩ := bound
  let Q := max Q₀ (max C (ρ+1+‖c‖))
  refine ⟨Q,le_max_left ..,?_⟩
  intro x hQ
  have inEnd : x∈(⋃ i,T i n)∪O n := by
    by_contra h
    exact not_lt_of_ge ((hC x h).trans ((le_max_left C _).trans (le_max_right Q₀ _))) hQ
  rcases inEnd with hT|hO
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hT
    have ki : k i≤n := (Finset.le_sup (f:=k) (Finset.mem_univ i)).trans (le_max_right _ _)
    have Ns := hk i x (td i ki hi)
    have Nsmall : 2*N x/s<1 := by
      apply (div_lt_iff₀ s0).mpr
      linarith only [Ns]
    have px := (actual_round_lapse_two_side_price d (p x) (N x) d0 (p0 x) (N0 x) (inv x)).2.1
    have yρ : dist (Y x) c<ρ+1 := by
      rw [R]
      change actualRoundLapseRadius d (p x) (N x)-ρ≤2*N x/s at px
      linarith only [px,Nsmall]
    have Cx : ‖Y x‖≤dist (Y x) c+‖c‖ := by
      rw [dist_eq_norm]
      have V := norm_add_le (Y x-c) c
      rwa [sub_add_cancel] at V
    have Qx : ρ+1+‖c‖≤Q := (le_max_right C _).trans (le_max_right Q₀ _)
    exact False.elim (by linarith only [Cx,yρ,Qx,hQ])
  · exact can n (le_max_left _ _) x hO

set_option maxHeartbeats 950000 in
theorem actual_round_original_sections_global_product_data
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι] [Nonempty ι]
    (Y : M→SpaceModel) (Yl : IsLocalHomeomorph Y) (c : SpaceModel)
    (d : ℝ) (d0 : 0≤d) (p N : M→ℝ) (pC : Continuous p) (NC : Continuous N)
    (p0 : ∀ x,0<p x) (N0 : ∀ x,0<N x) (inv : ∀ x,(p x)^2-(N x)^2=d^2)
    (radius : ∀ x,dist (Y x) c=actualRoundLapseRadius d (p x) (N x))
    (T : ι→ℕ→Set M) (O : ℕ→Set M)
    (td : ∀ i,Antitone (T i)) (od : Antitone O)
    (Topen : ∀ i n,IsOpen (T i n)) (Tnon : ∀ i n,(T i n).Nonempty)
    (Tdis : ∀ i j,i≠j→∀ n,Disjoint (T i n) (T j n))
    (core : ∀ n,IsCompact ((⋃ i,T i n)∪O n)ᶜ)
    (lim : ∀ i ε,0<ε→∃ n,∀ x∈T i n,N x<ε)
    (far : ∀ A : ℝ,∃ n,∀ x∈O n,A≤N x)
    (outer : SpaceModel→M) (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (R₀ M₀ : ℝ)
    (M0 : 0≤M₀) (n₀ : ℕ)
    (can : ∀ n≥n₀,∀ x∈O n,∃ z,R₀<‖z‖ ∧ x=outer z)
    (err : ∀ z,R₀<‖z‖→‖(actualRoundLapseScale d/2) • Y (outer z)-A z‖≤M₀)
    (df : ∀ z,R₀<‖z‖→DifferentiableAt ℝ
      (fun x=> (actualRoundLapseScale d/2) • Y (outer x)) z)
    (dlim : ∀ z,R₀<‖z‖→‖fderiv ℝ (fun x=> (actualRoundLapseScale d/2) • Y (outer x)) z-
      A.toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ)) :
    (∃! _i : ι,True) ∧
    ∃ P : M≃ₜ actualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere,
      ∀ x,(P x).1.val=Real.log (p x+N x)-Real.log (actualRoundLapseScale d) ∧
        (P x).2.val=Real.exp (-(P x).1.val) • (Y x-c) := by
  let ρ := actualRoundInnerRadius d
  let ℓ := fun x=>Real.log (p x+N x)-Real.log (actualRoundLapseScale d)
  have ρ0 : 0≤ρ := (actual_round_inner_radius_cases d d0).2.2
  have inside (x : M) : ρ<dist (Y x) c := by
    rw [radius]
    exact (actual_round_lapse_two_side_price d (p x) (N x) d0 (p0 x) (N0 x) (inv x)).1
  have sc (a b : ℝ) (ha : ρ<a) : IsCompact {x : M|dist (Y x) c∈Icc a b} := by
    have E : {x : M|dist (Y x) c∈Icc a b}={x : M|actualRoundLapseRadius d (p x) (N x)∈Icc a b} :=
      Set.ext (fun x=>by simp only [Set.mem_ofPred_eq, radius])
    rw [E]
    exact actual_round_compact_strips_from_original_ends d d0 p N pC NC p0 N0 inv T O td od core lim far a b ha
  obtain ⟨Q,_,past⟩ := actual_round_far_reached_in_original_outer_chart Y Yl.continuous c
    d d0 p N p0 N0 inv radius T O td core lim outer R₀ 0 n₀ can
  let s := actualRoundLapseScale d/2
  have s0 : 0<s := div_pos (actual_round_lapse_scale_positive d) (by norm_num)
  let Ys := fun x : M=>s • Y x
  let Q' := max (R₀+M₀) (s*Q)
  have scaledPast (x : M) (h : Q'<‖Ys x‖) : ∃ z,R₀<‖z‖ ∧ x=outer z := by
    have H := (le_max_right (R₀+M₀) (s*Q)).trans_lt h
    change s*Q<‖s • Y x‖ at H
    rw [norm_smul,Real.norm_of_nonneg s0.le] at H
    exact past x ((mul_lt_mul_iff_left₀ s0).mp (by simpa only [mul_comm s Q,mul_comm s ‖Y x‖] using H))
  obtain ⟨a,_,aa⟩ := actual_developing_has_one_far_physical_fibre Ys outer A R₀ M₀ Q' M0 (le_max_left ..)
    scaledPast err df dlim
  let v := s⁻¹ • a
  have S (x : M) : Ys x=a ↔ Y x=v := by
    change s • Y x=a ↔ Y x=s⁻¹ • a
    constructor
    · intro e
      rw [←e,smul_smul,inv_mul_cancel₀ s0.ne',one_smul]
    · intro e
      rw [e,smul_smul,mul_inv_cancel₀ s0.ne',one_smul]
  have vv : oneActualFibre Y v := by
    obtain ⟨⟨z⟩,K⟩ := aa
    refine ⟨⟨⟨z.val,(S z.val).mp z.property⟩⟩,?_⟩
    constructor
    intro x y
    have Kxy := K.elim (⟨x.val,(S x.val).mpr x.property⟩ : Ys ⁻¹' {a})
      ⟨y.val,(S y.val).mpr y.property⟩
    exact Subtype.ext (congrArg (fun z : Ys ⁻¹' {a}=>z.val) Kxy)
  have ar : ρ<dist v c := by
    obtain ⟨z⟩ := vv.1
    have Z : Y z.val=v := z.property
    rw [←Z]
    exact inside z.val
  obtain ⟨E,hE⟩ := actual_recovery_round_global_developing_on_exterior Y Yl c ρ ρ0 inside sc v ar vv
  have one := actual_round_development_has_one_original_inner_label Y c d d0 E hE p N pC NC p0 N0 inv radius
    T O td Topen Tnon Tdis core lim far
  have rho (x : M) : dist (Y x) c=Real.exp (ℓ x) := (radius x).trans
    (actual_round_exponential_level_reads_lapse_radius d (p x) (N x) (p0 x) (N0 x)).symm
  obtain ⟨P,rP⟩ := actual_recovery_one_global_round_product_same_coordinates Y ℓ c ρ ρ0 E hE rho
  exact ⟨one,P,fun x=>⟨(rP x).1,by rw [(rP x).1]; exact (rP x).2⟩⟩

#print axioms actual_round_far_reached_in_original_outer_chart
#print axioms actual_round_original_sections_global_product_data
end
end EMClassification.Tod3.Recovery