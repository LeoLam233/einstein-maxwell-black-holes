import integration_tod3.RecoveryActualRoundLevelSphere
import integration_tod3.RecoveryProperDeveloping

/-! The true round conic branch has an exact global development on
the ordinary Euclidean exterior. Compact radial strips provide
properness on the *whole* exterior of its inner sphere; a real
far-fibre injection excludes hidden extra sheets. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualRecoveryRadialExterior (c : SpaceModel) (r₀ : ℝ) : Set SpaceModel :=
  {y|r₀ < dist y c}

theorem actual_recovery_radial_exterior_open (c : SpaceModel) (r₀ : ℝ) :
    IsOpen (actualRecoveryRadialExterior c r₀) :=
  isOpen_lt continuous_const (continuous_id.dist continuous_const)

theorem actual_recovery_radial_exterior_preconnected
    (c : SpaceModel) (r₀ : ℝ) (r0 : 0≤r₀) :
    PreconnectedSpace (actualRecoveryRadialExterior c r₀) := by
  let S := GraphUnitSphere
  let I := Ioi r₀
  let F := fun u : S×I=>(c+u.2.val • u.1.val : SpaceModel)
  have fc : Continuous F := continuous_const.add
    ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst))
  have E (u : S×I) : r₀ < dist (F u) c := by
    change r₀ < dist (actualMPGreenSpherePoint c u.2.val u.1) c
    rw [actual_MP_sphere_ray_dist,abs_of_pos (r0.trans_lt u.2.property)]
    exact u.2.property
  let f : S×I→actualRecoveryRadialExterior c r₀ := fun u=>⟨F u,E u⟩
  have C : Continuous f := fc.subtype_mk _
  have dim : 1<Module.rank ℝ SpaceModel := by
    have n : Module.finrank ℝ SpaceModel=3 := by simp [SpaceModel]
    rw [←Module.finrank_eq_rank,n]
    norm_num
  let _ : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere dim (0:SpaceModel) 1)
  let _ : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioi r₀).isPreconnected
  have R : Surjective f := by
    intro y
    let r := dist y.val c
    have p : r₀ < r := y.property
    have pos : 0<r := r0.trans_lt p
    let w := r⁻¹ • (y.val-c)
    have u : w∈GraphUnitSphere := by
      change dist w (0:SpaceModel)=1
      rw [dist_zero_right]
      unfold w
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
      change r⁻¹*r=1
      exact inv_mul_cancel₀ pos.ne'
    refine ⟨(⟨w,u⟩,⟨r,p⟩),Subtype.ext ?_⟩
    change c+r • (r⁻¹ • (y.val-c))=y.val
    rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
    abel
  have pc : IsPreconnected (range f) := isPreconnected_range C
  rw [range_eq_univ.mpr R] at pc
  exact ⟨pc⟩

def actualRecoveryRoundExteriorRead
    {M : Type*} (Y : M→SpaceModel) (c : SpaceModel) (r₀ : ℝ)
    (inside : ∀ x,r₀ < dist (Y x) c) : M→actualRecoveryRadialExterior c r₀ :=
  fun x=>⟨Y x,inside x⟩

theorem actual_round_compact_ambient_cut_preimage
    {M : Type*} [TopologicalSpace M]
    (Y : M→SpaceModel) (Yc : Continuous Y) (c : SpaceModel) (r₀ : ℝ)
    (strip : ∀ (a b : ℝ),r₀ < a → IsCompact {x : M | dist (Y x) c∈Icc a b})
    (K : Set SpaceModel) (Kc : IsCompact K) (Ksub : K⊆actualRecoveryRadialExterior c r₀) :
    IsCompact (Y ⁻¹' K) := by
  rcases K.eq_empty_or_nonempty with h|h
  · rw [h,preimage_empty]
    exact isCompact_empty
  let r := fun y : SpaceModel=>dist y c
  have rc : Continuous r := continuous_id.dist continuous_const
  obtain ⟨m,mK,hm⟩ := Kc.exists_isMinOn (f:=r) h rc.continuousOn
  obtain ⟨zM,_zMK,hM⟩ := Kc.exists_isMaxOn (f:=r) h rc.continuousOn
  have S : IsCompact {x : M|dist (Y x) c∈Icc (r m) (r zM)} := strip (r m) (r zM) (Ksub mK)
  have sub : Y ⁻¹' K⊆{x : M|dist (Y x) c∈Icc (r m) (r zM)} := by
    intro x hx
    change Y x∈K at hx
    exact ⟨hm hx,hM hx⟩
  exact S.of_isClosed_subset (Kc.isClosed.preimage Yc) sub

theorem actual_round_exterior_compact_from_same_radial_strips
    {M : Type*} [TopologicalSpace M]
    (Y : M→SpaceModel) (Yc : Continuous Y) (c : SpaceModel) (r₀ : ℝ)
    (inside : ∀ x,r₀ < dist (Y x) c)
    (strip : ∀ (a b : ℝ),r₀ < a → IsCompact {x : M | dist (Y x) c∈Icc a b}) :
    IsProperMap (actualRecoveryRoundExteriorRead Y c r₀ inside) := by
  let f := actualRecoveryRoundExteriorRead Y c r₀ inside
  let _ : LocallyCompactSpace (actualRecoveryRadialExterior c r₀) :=
    (actual_recovery_radial_exterior_open c r₀).locallyCompactSpace
  have fc : Continuous f := Yc.subtype_mk _
  refine isProperMap_iff_isCompact_preimage.mpr ⟨fc,?_⟩
  intro K Kc
  let A : Set SpaceModel := (Subtype.val : actualRecoveryRadialExterior c r₀→SpaceModel) '' K
  have E : f ⁻¹' K=Y ⁻¹' A := by
    ext x
    constructor
    · intro h
      exact ⟨f x,h,rfl⟩
    · rintro ⟨y,hy,e⟩
      have e' : y=f x := Subtype.ext e
      change f x∈K
      exact e' ▸ hy
  have H : A⊆actualRecoveryRadialExterior c r₀ := by
    rintro y ⟨q,_,rfl⟩
    exact q.property
  rw [E]
  exact actual_round_compact_ambient_cut_preimage Y Yc c r₀ strip A
    (Kc.image continuous_subtype_val) H
theorem actual_recovery_round_global_developing_on_exterior
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (Y : M→SpaceModel) (Yl : IsLocalHomeomorph Y) (c : SpaceModel) (r₀ : ℝ) (r0 : 0≤r₀)
    (inside : ∀ x,r₀ < dist (Y x) c)
    (strip : ∀ (a b : ℝ),r₀ < a → IsCompact {x : M | dist (Y x) c∈Icc a b})
    (a : SpaceModel) (ac : r₀ < dist a c) (seed : oneActualFibre Y a) :
    ∃ E : M ≃ₜ actualRecoveryRadialExterior c r₀,∀ x,(E x).val=Y x := by
  let f := actualRecoveryRoundExteriorRead Y c r₀ inside
  let p : actualRecoveryRadialExterior c r₀ := ⟨a,ac⟩
  let _ : PreconnectedSpace (actualRecoveryRadialExterior c r₀) :=
    actual_recovery_radial_exterior_preconnected c r₀ r0
  have fc : Continuous f := Yl.continuous.subtype_mk _
  have Yf : IsLocalHomeomorph ((Subtype.val : actualRecoveryRadialExterior c r₀→SpaceModel) ∘ f) := Yl
  have L : IsLocalHomeomorph f :=
    Yf.of_comp (actual_recovery_radial_exterior_open c r₀).isOpenEmbedding_subtypeVal.isLocalHomeomorph fc
  have P : IsProperMap f := actual_round_exterior_compact_from_same_radial_strips Y Yl.continuous c r₀ inside strip
  obtain ⟨⟨x,hx⟩,K⟩ := seed
  have N : oneActualFibre f p := by
    have X : f x=p := Subtype.ext hx
    refine ⟨⟨⟨x,X⟩⟩,⟨fun y z=>?_⟩⟩
    have yX : Y y.val=a := congrArg Subtype.val y.property
    have zX : Y z.val=a := congrArg Subtype.val z.property
    have Q := K.elim (⟨y.val,yX⟩ : Y ⁻¹' {a}) ⟨z.val,zX⟩
    exact Subtype.ext (congrArg (fun w : Y ⁻¹' {a}=>w.val) Q)
  let G := (Equiv.ofBijective f (actual_developing_map_bijective P L N)).toHomeomorphOfContinuousOpen
    fc L.isOpenMap
  exact ⟨G,fun _=>rfl⟩

#print axioms actual_recovery_radial_exterior_preconnected
#print axioms actual_round_compact_ambient_cut_preimage
#print axioms actual_round_exterior_compact_from_same_radial_strips
#print axioms actual_recovery_round_global_developing_on_exterior
end
end EMClassification.Tod3.Recovery
