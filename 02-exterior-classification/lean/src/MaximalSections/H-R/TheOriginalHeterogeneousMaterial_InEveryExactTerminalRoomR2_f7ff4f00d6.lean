import C30RTod5TheTwoTrueAngularDriftsAndTheirPositiveScreenMoveBetweenTheOriginalHeterogeneousAngleModelsAndOneFillingModel
import C30RTod5ActualProductRimsR4

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {Y V : I→Type*} [∀ i,TopologicalSpace (Y i)] [∀i,NormedAddCommGroup (V i)] [∀i,NormedSpace ℝ (V i)]
  [∀ i,ChartedSpace (V i) (Y i)] {J : I→Type*}

/-- Intrinsic fields on each true original label, before any choice of its
native angular chart. The two angular drifts lie in the same tangent space
as the metric which is used in the cap. -/
structure C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (Y : I→Type*)
    {V : I→Type*} [∀ i,TopologicalSpace (Y i)] [∀i,NormedAddCommGroup (V i)] [∀i,NormedSpace ℝ (V i)] [∀ i,ChartedSpace (V i) (Y i)] where
  Γ : ∀ i,ℝ→Y i→ℝ
  γ : ∀ i,ℝ→(y : Y i)→TangentSpace (𝓘(ℝ,V i)) y→L[ℝ]TangentSpace (𝓘(ℝ,V i)) y→L[ℝ]ℝ
  Yfield : ∀ i,ℝ→(y : Y i)→TangentSpace (𝓘(ℝ,V i)) y
  Wfield : ∀ i,ℝ→(y : Y i)→TangentSpace (𝓘(ℝ,V i)) y

namespace C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels

variable (P : C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=V) Y)
  (θ : ∀ i,J i→OpenPartialHomeomorph (Y i) E)

def capGamma (j : Σ i,J i) (z : ℝ×E) : ℝ :=
  P.Γ j.1 z.1 ((θ j.1 j.2).symm z.2)

def capScreen (j : Σ i,J i) (z : ℝ×E) : E→L[ℝ]E→L[ℝ]ℝ :=
  let B : E→L[ℝ](V j.1) := mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,V j.1)) (θ j.1 j.2).symm z.2
  let g : (V j.1)→L[ℝ](V j.1)→L[ℝ]ℝ := P.γ j.1 z.1 ((θ j.1 j.2).symm z.2)
  g.bilinearComp B B

def capY (j : Σ i,J i) (z : ℝ×E) : E :=
  let y := (θ j.1 j.2).symm z.2
  mfderiv (𝓘(ℝ,V j.1)) (𝓘(ℝ,E)) (θ j.1 j.2) y (P.Yfield j.1 z.1 y)

def capW (j : Σ i,J i) (z : ℝ×E) : E :=
  let y := (θ j.1 j.2).symm z.2
  mfderiv (𝓘(ℝ,V j.1)) (𝓘(ℝ,E)) (θ j.1 j.2) y (P.Wfield j.1 z.1 y)

private theorem c30rTod5_each_true_heterogeneous_angular_inverse_preserves_nonzero_actual_tangent_legs
    (i : I) (e : OpenPartialHomeomorph (Y i) E) (z : E) (Z : z∈e.target)
    (S : ContMDiffOn (𝓘(ℝ,V i)) (𝓘(ℝ,E)) ∞ e e.source)
    (T : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,V i)) ∞ e.symm e.target)
    (u : E) (U : u≠0) : mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,V i)) e.symm z u≠0 := by
  have B := (T.contMDiffAt (e.open_target.mem_nhds Z)).mdifferentiableAt (by simp)
  have F := (S.contMDiffAt (e.open_source.mem_nhds (e.map_target Z))).mdifferentiableAt (by simp)
  have same : (e∘e.symm : E→E)=ᶠ[𝓝 z] id :=
    (e.open_target.eventually_mem Z).mono (fun x X=>e.right_inv X)
  have d := mfderiv_comp_apply z F B (u : TangentSpace (𝓘(ℝ,E)) z)
  have h := same.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=𝓘(ℝ,E))
  rw [mfderiv_id] at h
  have j : (mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) e (e.symm z))
      (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,V i)) e.symm z u)=u :=
    d.symm.trans (DFunLike.congr_fun h u)
  intro no
  rw [no,map_zero] at j
  exact U j.symm

variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
  {H : ClassificationInput (M:=M) (S:=U)}
variable {K : Set (C30RBase H)} {d : K→ℝ}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) (Σ i,J i) E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I}
  {S₀ : Set ℝ}

/-- This assembles the native cap seed from the same genuine terminal
sources and targets and the true angular fields. Smoothness needs only
their actual four coordinate readings, which are fixed by these intrinsic
fields. Positivity and angular change are then derived, not supplied by
another angular model on another filling. -/
def to_actual_original_angular_cap_seed
    (e : ∀ i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i)) (p : I→OpenPartialHomeomorph ℝ ℝ)
    (labels : R.label=Sigma.fst)
    (src : ∀ j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (tgt : ∀ j,(A.terminal j).target=(fun z : Ici (0:ℝ)×E=>(z.1.val,z.2)) ⁻¹'
      (c30rTod5PhysicalRimChart e p θ j).target)
    (read : ∀ j q,q∈(A.terminal j).source →
      ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (θS : ∀ i j,ContMDiffOn (𝓘(ℝ,V i)) (𝓘(ℝ,E)) ∞ (θ i j) (θ i j).source)
    (θI : ∀ i j,ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,V i)) ∞ (θ i j).symm (θ i j).target)
    (kind : I→C30RTod5OriginalCapType) (scale gapUnits timeUnits κ : I→ℝ)
    (sP : ∀ i,0<scale i) (gP : ∀ i,0<gapUnits i) (tP : ∀ i,0<timeUnits i)
    (κP : ∀ i,kind i=.nondegenerate→0<κ i) (param : ∀ s∈S₀,0<s)
    (intrinsic : ∀ i s,s∈S₀→∀ y : Y i,
      0<P.Γ i s y ∧ (∀ u v,P.γ i s y u v=P.γ i s y v u) ∧
      ∀ u,u≠0→0<P.γ i s y u u)
    (smooth : ∀ j,
      let b := S₀×ˢ (Prod.snd '' (A.terminal j).target)
      ContDiffOn ℝ ∞ (P.capGamma θ j) b ∧ ContDiffOn ℝ ∞ (P.capScreen θ j) b ∧
      ContDiffOn ℝ ∞ (P.capY θ j) b ∧ ContDiffOn ℝ ∞ (P.capW θ j) b)
    (outer : ∀ j,kind (R.label j)=.asymptoticallyFlat→∀ q∈(A.terminal j).source,
      0<3*scale (R.label j)-d q/gapUnits (R.label j)) :
    C30RTod5OriginalAngularCapSeed R S₀ := by
  have angularTarget (j : Σ i,J i) (z : Ici (0:ℝ)×E) (Z : z∈(A.terminal j).target) :
      z.2∈(θ j.1 j.2).target := by
    rw [tgt j] at Z
    change ((z.1.val∈(p j.1).target ∧ z.2∈(θ j.1 j.2).target) ∧
      ((p j.1).symm z.1.val,(θ j.1 j.2).symm z.2)∈(e j.1).target) at Z
    exact Z.1.2
  have angularSource (j : Σ i,J i) (q : K) (Q : q∈(A.terminal j).source) :
      (e j.1 q.val).2∈(θ j.1 j.2).source ∧
        (A.terminal j q).2=θ j.1 j.2 (e j.1 q.val).2 := by
    have X := Q
    rw [src j] at X
    change (q.val∈(e j.1).source ∧ (e j.1 q.val).1∈(p j.1).source ∧
      (e j.1 q.val).2∈(θ j.1 j.2).source) at X
    exact ⟨X.2.2,congrArg Prod.snd (read j q Q)⟩
  refine
    { kind := kind
      scale := scale
      gapUnits := gapUnits
      timeUnits := timeUnits
      κ := κ
      scalePos := sP
      gapUnitsPos := gP
      timeUnitsPos := tP
      κPos := κP
      paramPos := param
      Γ := P.capGamma θ
      γ := P.capScreen θ
      Y := P.capY θ
      W := P.capW θ
      smooth := smooth
      positive := ?_
      angularChange := ?_
      oldPositiveOuterRadius := outer }
  · intro j z Z
    obtain ⟨w,W,r⟩ := Z.2
    have ZT : z.2∈(θ j.1 j.2).target := r ▸ angularTarget j w W
    let y := (θ j.1 j.2).symm z.2
    let B := mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,V j.1)) (θ j.1 j.2).symm z.2
    obtain ⟨a,b,c⟩ := intrinsic j.1 z.1 Z.1 y
    refine ⟨a,fun u v=>b (B u) (B v),?_⟩
    intro u U
    exact c (B u) (c30rTod5_each_true_heterogeneous_angular_inverse_preserves_nonzero_actual_tangent_legs
      j.1 (θ j.1 j.2) z.2 ZT (θS j.1 j.2) (θI j.1 j.2) u U)
  · rintro ⟨i,j⟩ ⟨k,l⟩ same
    have roots : (⟨i,j⟩ : Σ i,J i).1=(⟨k,l⟩ : Σ i,J i).1 := by
      rw [labels] at same
      exact same
    change i=k at roots
    subst k
    let a := θ i j
    let b := θ i l
    let φ : E→E := b∘a.symm
    refine ⟨φ,?_,?_⟩
    · intro q Q
      obtain ⟨aq,ax⟩ := angularSource ⟨i,j⟩ q Q.1
      obtain ⟨_,bx⟩ := angularSource ⟨i,l⟩ q Q.2
      rw [ax,bx]
      change b ((e i q.val).2)=b (a.symm (a ((e i q.val).2)))
      rw [a.left_inv aq]
    · intro q Q s _
      obtain ⟨aq,ax⟩ := angularSource ⟨i,j⟩ q Q.1
      obtain ⟨bq,bx⟩ := angularSource ⟨i,l⟩ q Q.2
      let y := (e i q.val).2
      have a₀ : a.symm (a y)=y := a.left_inv aq
      have b₀ : b.symm (b y)=y := b.left_inv bq
      let D₀ := mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,V i)) a.symm (a y)
      let D₁ := mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,V i)) b.symm (b y)
      let U₀ := mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) a y
      let U₁ := mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) b y
      let P₀ := fderiv ℝ φ (a y)
      obtain ⟨hG,hγ,hY,hW⟩ :=
        c30rTod5_the_same_heterogeneous_angular_transition_moves_the_original_gamma_screen_and_both_physical_drifts_to_the_common_filling_model
          a b y aq bq (θS i j) (θI i j) (θS i l) (θI i l)
          (P.Γ i s) (P.γ i s y) (P.Yfield i s y) (P.Wfield i s y)
      let ζ (k : J i) := (A.terminal ⟨i,k⟩ q).2
      have aj : ζ j=a y := ax
      have bl : ζ l=b y := bx
      change P.capGamma θ ⟨i,j⟩ (s,ζ j)=P.capGamma θ ⟨i,l⟩ (s,ζ l) ∧
        (∀ u v,P.capScreen θ ⟨i,l⟩ (s,ζ l) (fderiv ℝ φ (ζ j) u) (fderiv ℝ φ (ζ j) v)=
          P.capScreen θ ⟨i,j⟩ (s,ζ j) u v) ∧
        fderiv ℝ φ (ζ j) (P.capY θ ⟨i,j⟩ (s,ζ j))=P.capY θ ⟨i,l⟩ (s,ζ l) ∧
        fderiv ℝ φ (ζ j) (P.capW θ ⟨i,j⟩ (s,ζ j))=P.capW θ ⟨i,l⟩ (s,ζ l)
      rw [aj,bl]
      change P.Γ i s (a.symm (a y))=P.Γ i s (b.symm (b y)) ∧
        (∀ u v,P.γ i s (b.symm (b y)) (D₁ (P₀ u)) (D₁ (P₀ v))=
          P.γ i s (a.symm (a y)) (D₀ u) (D₀ v)) ∧
        P₀ ((mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) a (a.symm (a y))) (P.Yfield i s (a.symm (a y))))=
          (mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) b (b.symm (b y))) (P.Yfield i s (b.symm (b y))) ∧
        P₀ ((mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) a (a.symm (a y))) (P.Wfield i s (a.symm (a y))))=
          (mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) b (b.symm (b y))) (P.Wfield i s (b.symm (b y)))
      rw [a₀,b₀]
      exact ⟨rfl,hγ,hY,hW⟩

end C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels.to_actual_original_angular_cap_seed
