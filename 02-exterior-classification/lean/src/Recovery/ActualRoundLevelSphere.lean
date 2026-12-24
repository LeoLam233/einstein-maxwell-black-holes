import integration_tod3.RecoveryActualPuncturedHomeomorphism
import integration_tod3.RecoveryActualRoundSphereStableFrame
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

/-! A compact connected-component-free level of the actual conic
developing map is the whole round sphere whenever the actual
outer-level injectivity is available. No model sphere or
axisymmetry is assumed inside the spatial level. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualRecoveryRoundLevel {M : Type*} (ℓ : M→ℝ) (s : ℝ) : Set M :=
  {x|ℓ x=s}

def actualRecoveryRoundLevelRead
    {M : Type*} (Y : M→SpaceModel) (ℓ : M→ℝ) (c : SpaceModel)
    (R : ∀ x,dist (Y x) c=Real.exp (ℓ x)) (s : ℝ) :
    actualRecoveryRoundLevel ℓ s→sphere c (Real.exp s) :=
  fun x=>⟨Y x.val,by rw [mem_sphere,R x.val,x.property]⟩

theorem actual_recovery_round_level_sphere_range_eq
    {M : Type*} (Y : M→SpaceModel) (ℓ : M→ℝ) (c : SpaceModel)
    (R : ∀ x,dist (Y x) c=Real.exp (ℓ x)) (s : ℝ) :
    range (actualRecoveryRoundLevelRead Y ℓ c R s)=
      (Subtype.val : sphere c (Real.exp s)→SpaceModel) ⁻¹' range Y := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rintro ⟨x,e⟩
    have H : ℓ x=s := Real.exp_injective ((R x).symm.trans (by rw [e]; exact y.property))
    exact ⟨⟨x,H⟩,Subtype.ext e⟩

theorem actual_recovery_round_level_real_open
    {M : Type*} [TopologicalSpace M] (Y : M→SpaceModel) (Yo : IsOpenMap Y)
    (ℓ : M→ℝ) (c : SpaceModel) (R : ∀ x,dist (Y x) c=Real.exp (ℓ x)) (s : ℝ) :
    IsOpenMap (actualRecoveryRoundLevelRead Y ℓ c R s) := by
  intro U Uo
  obtain ⟨W,Wo,UW⟩ := isOpen_induced_iff.mp Uo
  have e : actualRecoveryRoundLevelRead Y ℓ c R s '' U=
      (Subtype.val : sphere c (Real.exp s)→SpaceModel) ⁻¹' (Y '' W) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' : x∈Subtype.val ⁻¹' W := by rwa [UW]
      exact ⟨x.val,mem_preimage.mp hx',rfl⟩
    · rintro ⟨x,hx,eq⟩
      have H : ℓ x=s := Real.exp_injective ((R x).symm.trans (by rw [eq]; exact y.property))
      let z : actualRecoveryRoundLevel ℓ s := ⟨x,H⟩
      exact ⟨z,by rw [←UW]; exact hx,Subtype.ext eq⟩
  rw [e]
  exact (Yo W Wo).preimage continuous_subtype_val

theorem actual_recovery_round_level_is_full_real_sphere
    {M : Type*} [TopologicalSpace M] (Y : M→SpaceModel) (Yl : IsLocalHomeomorph Y)
    (ℓ : M→ℝ) (c : SpaceModel) (R : ∀ x,dist (Y x) c=Real.exp (ℓ x)) (s : ℝ)
    (nonempty : (actualRecoveryRoundLevel ℓ s).Nonempty)
    (compact : IsCompact (actualRecoveryRoundLevel ℓ s))
    (inj : Set.InjOn Y (actualRecoveryRoundLevel ℓ s)) :
    ∃ e : (actualRecoveryRoundLevel ℓ s) ≃ₜ sphere c (Real.exp s),
      ∀ x,(e x : SpaceModel)=Y x.val := by
  let Z := actualRecoveryRoundLevelRead Y ℓ c R s
  have Zo := actual_recovery_round_level_real_open Y Yl.isOpenMap ℓ c R s
  have Zc : Continuous Z := (Yl.continuous.comp continuous_subtype_val).subtype_mk _
  let _ : CompactSpace (actualRecoveryRoundLevel ℓ s) := isCompact_iff_compactSpace.mp compact
  have dim : Module.finrank ℝ SpaceModel=3 := by simp [SpaceModel]
  have M : 1<Module.rank ℝ SpaceModel := by rw [←Module.finrank_eq_rank,dim]; norm_num
  let _ : PreconnectedSpace (sphere c (Real.exp s)) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere M c (Real.exp s))
  have o : IsOpen (range Z) := Zo.isOpen_range
  have cl : IsClosed (range Z) := (isCompact_range Zc).isClosed
  have n : (range Z).Nonempty := by
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨Z ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩⟩
  have Zall : range Z=univ := (isClopen_iff.mp ⟨cl,o⟩).resolve_left n.ne_empty
  have sZ : Surjective Z := fun y=>show y∈range Z by rw [Zall]; exact mem_univ y
  have iZ : Injective Z := fun x y e=>Subtype.ext
    (inj x.property y.property (congrArg Subtype.val e))
  let E := (Equiv.ofBijective Z ⟨iZ,sZ⟩).toHomeomorphOfContinuousOpen Zc Zo
  exact ⟨E,fun _=>rfl⟩

#print axioms actual_recovery_round_level_sphere_range_eq
#print axioms actual_recovery_round_level_real_open
#print axioms actual_recovery_round_level_is_full_real_sphere
end
end EMClassification.Tod3.Recovery

