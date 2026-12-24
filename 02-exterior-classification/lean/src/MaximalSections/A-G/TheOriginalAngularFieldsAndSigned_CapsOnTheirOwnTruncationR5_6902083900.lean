import C30RTod5TheSamePhysicalCappedTubesProduceTheModelOfTheActualTruncationR4

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M U E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ClassificationInput (M:=M) (S:=U)}
variable {K : Set (C30RBase H)} {d : K → ℝ} {T N : Type*} [Fintype N]
variable {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
variable {L : (ℝ×E)≃L[ℝ]SpaceModel} {S₀ : Set ℝ}
variable {R : C30RTod5ActualSameTruncationShellRoster A L N}

inductive C30RTod5OriginalCapType where
  | asymptoticallyFlat | nondegenerate | degenerate

private def c30rTod5CapSignedDomain (j : T) : Set (ℝ×SpaceModel) :=
  S₀×ˢ ((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target

private def c30rTod5CapAngleDomain (j : T) : Set (ℝ×E) :=
  S₀×ˢ (Prod.snd '' (A.terminal j).target)

private def c30rTod5CapNativeAngle (L : (ℝ×E)≃L[ℝ]SpaceModel) (z : ℝ×SpaceModel) : ℝ×E :=
  (z.1,(L.symm z.2).2)

/-- Only the genuine angular fields and the fixed physical units are
given. In particular there is no signed radial metric, rounded tensor,
Lorentz cone, or four-dimensional cocycle among the inputs. The angular
fields are written in the actual terminal charts from the same roster. -/
structure C30RTod5OriginalAngularCapSeed
    (R : C30RTod5ActualSameTruncationShellRoster A L N) (S₀ : Set ℝ) where
  kind : N → C30RTod5OriginalCapType
  scale : N → ℝ
  gapUnits : N → ℝ
  timeUnits : N → ℝ
  κ : N → ℝ
  scalePos : ∀ i,0<scale i
  gapUnitsPos : ∀ i,0<gapUnits i
  timeUnitsPos : ∀ i,0<timeUnits i
  κPos : ∀ i,kind i=.nondegenerate → 0<κ i
  paramPos : ∀ s∈S₀,0<s
  Γ : T → (ℝ×E) → ℝ
  γ : T → (ℝ×E) → E→L[ℝ]E→L[ℝ]ℝ
  Y : T → (ℝ×E) → E
  W : T → (ℝ×E) → E
  smooth : ∀ j,
    let b : Set (ℝ×E) := S₀×ˢ (Prod.snd '' (A.terminal j).target)
    ContDiffOn ℝ ∞ (Γ j) b ∧ ContDiffOn ℝ ∞ (γ j) b ∧
      ContDiffOn ℝ ∞ (Y j) b ∧ ContDiffOn ℝ ∞ (W j) b
  positive : ∀ (j : T) (w : ℝ×E),w∈S₀×ˢ (Prod.snd '' (A.terminal j).target) →
    0<Γ j w ∧ (∀ u v,γ j w u v=γ j w v u) ∧ ∀ u,u≠0→0<γ j w u u
  angularChange : ∀ j k,R.label j=R.label k →
    ∃ φ : E → E,
      (∀ q∈(A.terminal j).source∩(A.terminal k).source,(A.terminal k q).2=φ (A.terminal j q).2) ∧
      ∀ q∈(A.terminal j).source∩(A.terminal k).source,∀ s∈S₀,
        let a := (s,(A.terminal j q).2)
        let b := (s,(A.terminal k q).2)
        let P := fderiv ℝ φ a.2
        Γ j a=Γ k b ∧ (∀ u v,γ k b (P u) (P v)=γ j a u v) ∧
          P (Y j a)=Y k b ∧ P (W j a)=W k b
  oldPositiveOuterRadius : ∀ j, kind (R.label j)=.asymptoticallyFlat → ∀ q∈(A.terminal j).source,
    0<3*scale (R.label j)-d q/gapUnits (R.label j)

namespace C30RTod5OriginalAngularCapSeed

private theorem signed_target_has_its_own_original_angle (j : T) :
    MapsTo (c30rTod5CapNativeAngle L) (c30rTod5CapSignedDomain (A:=A) (L:=L) (S₀:=S₀) j)
      (c30rTod5CapAngleDomain (A:=A) (S₀:=S₀) j) := by
  intro z Z
  have H : L.symm z.2∈(A.writtenDoubleChart (.inr j)).target :=
    (A.closedWrittenDoubleCover.repackNativeChart_target L (.inr j) z.2).mp Z.2
  change actualFillingAbsCollarCoord (L.symm z.2)∈(A.terminal j).target at H
  exact ⟨Z.1,mem_image_of_mem Prod.snd H⟩

private theorem signed_room_reads_original_gap_and_angle (j : T) (x : ActualFillingDouble d) :
    L.symm (((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)) x) =
      (x.val.1,(A.terminal j x.val.2).2) := by
  change L.symm (L (A.writtenDoubleChart (.inr j) x))=_
  rw [L.symm_apply_apply]
  rfl

private theorem signed_room_source_is_original_half_source (j : T) (x : ActualFillingDouble d)
    (X : x∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).source) :
    x.val.2∈(A.terminal j).source := by
  change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr j)).source at X
  rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inr j)] at X
  exact X

variable (P : C30RTod5OriginalAngularCapSeed R S₀)

private def ell (j : T) (z : ℝ×SpaceModel) := (L.symm z.2).1/P.gapUnits (R.label j)

private def b (j : T) (z : ℝ×SpaceModel) : ℝ :=
  match P.kind (R.label j) with
  | .asymptoticallyFlat =>
    c30rTod5TrueOuterRadius (P.scale (R.label j)) (3*P.scale (R.label j)-|P.ell j z|)
  | _ => c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) (P.ell j z)

private def a (j : T) (z : ℝ×SpaceModel) : ℝ :=
  (P.timeUnits (R.label j))^2 *
    (match P.kind (R.label j) with
    | .asymptoticallyFlat => c30rTod5TrueADMEndH z.1/(c30rTod5TrueADMEndQ z.1)^2
    | .nondegenerate => P.Γ j (c30rTod5CapNativeAngle L z)*(P.κ (R.label j)*P.b j z)^2
    | .degenerate => P.Γ j (c30rTod5CapNativeAngle L z)*(P.b j z)^2)

private def r (j : T) (z : ℝ×SpaceModel) : ℝ :=
  (match P.kind (R.label j) with
    | .asymptoticallyFlat => c30rTod5TrueADMEndH z.1
    | .nondegenerate => P.Γ j (c30rTod5CapNativeAngle L z)
    | .degenerate => P.Γ j (c30rTod5CapNativeAngle L z)/(P.b j z)^2)/(P.gapUnits (R.label j))^2

private def g (j : T) (z : ℝ×SpaceModel) : E→L[ℝ]E→L[ℝ]ℝ :=
  (match P.kind (R.label j) with
   | .asymptoticallyFlat => c30rTod5TrueADMEndH z.1*(P.b j z)^2
   | _ => (1:ℝ)) • P.γ j (c30rTod5CapNativeAngle L z)

private def Z (j : T) (z : ℝ×SpaceModel) : E :=
  (P.timeUnits (R.label j)) •
    (match P.kind (R.label j) with
    | .asymptoticallyFlat => 0
    | .nondegenerate => P.Y j (c30rTod5CapNativeAngle L z)
    | .degenerate => P.Y j (c30rTod5CapNativeAngle L z)+P.b j z • P.W j (c30rTod5CapNativeAngle L z))

private theorem outer_scalar_data (s : ℝ) (sp : 0<s) :
    0<c30rTod5TrueADMEndH s ∧ 0<c30rTod5TrueADMEndQ s ∧
      ContDiffAt ℝ ∞ c30rTod5TrueADMEndH s ∧ ContDiffAt ℝ ∞ c30rTod5TrueADMEndQ s := by
  let t := fun x : ℝ=>x*(1+x)/2
  have tp : 0<t s := by dsimp only [t]; positivity
  have tc : ContDiffAt ℝ ∞ t s := by unfold t; fun_prop
  have sc : ContDiffAt ℝ ∞ (fun x : ℝ=>x^2) s := by fun_prop
  have rc : ContDiffAt ℝ ∞ (fun x : ℝ=>(t x)^(-(2:ℝ)/3)) s :=
    (Real.contDiffAt_rpow_const_of_ne (n:=∞) (p:=(-(2:ℝ)/3)) tp.ne').comp s tc
  refine ⟨mul_pos (sq_pos_of_pos sp) (Real.rpow_pos_of_pos tp _),div_pos (by positivity) (by positivity),sc.mul rc,?_⟩
  have nc : ContDiffAt ℝ ∞ (fun x : ℝ=>2*x) s := by fun_prop
  have dc : ContDiffAt ℝ ∞ (fun x : ℝ=>1+x) s := by fun_prop
  exact nc.div dc (by positivity)

private theorem b_smooth (j : T) : ContDiff ℝ ∞ (P.b j) := by
  have raw : ContDiff ℝ ∞ (fun z : ℝ×SpaceModel=>(L.symm z.2).1) :=
    contDiff_fst.comp (L.symm.contDiff.comp contDiff_snd)
  have el : ContDiff ℝ ∞ (P.ell j) := raw.div_const _
  have σ := P.scalePos (R.label j)
  have outerC := (c30rTod5_actual_harmonic_outer_radius_has_its_exact_native_and_terminal_regions _ σ).2.2.2.2
  have innerC := (c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units _ σ).2.2.2.2.1
  delta b
  cases h : P.kind (R.label j)
  · simpa only [h,Function.comp_def] using outerC.comp el
  · simpa only [h,Function.comp_def] using innerC.comp el
  · simpa only [h,Function.comp_def] using innerC.comp el

private theorem b_positive (j : T) (z : ℝ×SpaceModel)
    (hz : z∈c30rTod5CapSignedDomain (A:=A) (L:=L) (S₀:=S₀) j) : 0<P.b j z := by
  let C := A.closedWrittenDoubleCover.repackNative L
  let x := (C.chart (.inr j)).symm z.2
  have X : x∈(C.chart (.inr j)).source := (C.chart (.inr j)).map_target hz.2
  have e : C.chart (.inr j) x=z.2 := (C.chart (.inr j)).right_inv hz.2
  have v : L.symm z.2=(x.val.1,(A.terminal j x.val.2).2) :=
    (congrArg L.symm e).symm.trans (signed_room_reads_original_gap_and_angle j x)
  have el : |P.ell j z|=d x.val.2/P.gapUnits (R.label j) := by
    unfold ell
    rw [v,abs_div,abs_of_pos (P.gapUnitsPos _),actualFillingDouble_abs_coordinate d A.dnonneg x]
  have σ := P.scalePos (R.label j)
  have i := (c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units _ σ).2.2.2.2.2.1
  cases h : P.kind (R.label j)
  · have p := P.oldPositiveOuterRadius j h x.val.2 (signed_room_source_is_original_half_source j x X)
    have a := (c30rTod5_actual_harmonic_outer_radius_has_its_exact_native_and_terminal_regions _ σ).2.1
    simpa only [b,h,el] using a _ p
  · simpa only [b,h] using i (P.ell j z)
  · simpa only [b,h] using i (P.ell j z)

private theorem seed_cap_smooth (j : T) :
    let O := c30rTod5CapSignedDomain (A:=A) (L:=L) (S₀:=S₀) j
    ContDiffOn ℝ ∞ (P.a j) O ∧ ContDiffOn ℝ ∞ (P.r j) O ∧
      ContDiffOn ℝ ∞ (P.g j) O ∧ ContDiffOn ℝ ∞ (P.Z j) O := by
  intro O
  have h : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>c30rTod5TrueADMEndH z.1) O := by
    intro z H
    exact ((outer_scalar_data z.1 (P.paramPos z.1 H.1)).2.2.1.comp z contDiffAt_fst).contDiffWithinAt
  have q : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>c30rTod5TrueADMEndQ z.1) O := by
    intro z H
    exact ((outer_scalar_data z.1 (P.paramPos z.1 H.1)).2.2.2.comp z contDiffAt_fst).contDiffWithinAt
  have qn (z : ℝ×SpaceModel) (A : z∈O) : (c30rTod5TrueADMEndQ z.1)^2≠0 :=
    (sq_pos_of_pos (outer_scalar_data z.1 (P.paramPos z.1 A.1)).2.1).ne'
  have bC : ContDiffOn ℝ ∞ (P.b j) O := (P.b_smooth j).contDiffOn
  have bn (z : ℝ×SpaceModel) (A : z∈O) : (P.b j z)^2≠0 := (sq_pos_of_pos (P.b_positive j z A)).ne'
  have dA : ContDiff ℝ ∞ (c30rTod5CapNativeAngle L) :=
    contDiff_fst.prodMk (contDiff_snd.comp (L.symm.contDiff.comp contDiff_snd))
  have M := signed_target_has_its_own_original_angle (A:=A) (L:=L) (S₀:=S₀) j
  obtain ⟨gc,Gc,yc,wc⟩ := P.smooth j
  have C : ContDiffOn ℝ ∞ (P.Γ j ∘ c30rTod5CapNativeAngle L) O := gc.comp dA.contDiffOn M
  have G : ContDiffOn ℝ ∞ (P.γ j ∘ c30rTod5CapNativeAngle L) O := Gc.comp dA.contDiffOn M
  have Y : ContDiffOn ℝ ∞ (P.Y j ∘ c30rTod5CapNativeAngle L) O := yc.comp dA.contDiffOn M
  have W : ContDiffOn ℝ ∞ (P.W j ∘ c30rTod5CapNativeAngle L) O := wc.comp dA.contDiffOn M
  let c := P.timeUnits (R.label j)
  let v := P.gapUnits (R.label j)
  have cC : ContDiffOn ℝ ∞ (fun _ : ℝ×SpaceModel=>c^2) O := contDiffOn_const
  have rC : ContDiffOn ℝ ∞ (fun _ : ℝ×SpaceModel=>c) O := contDiffOn_const
  have kC : ContDiffOn ℝ ∞ (fun _ : ℝ×SpaceModel=>P.κ (R.label j)) O := contDiffOn_const
  letI innerSpace : NormedSpace ℝ (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
  letI outerSpace : NormedSpace ℝ (E→L[ℝ]E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
  have scaledScreen : ContDiffOn ℝ ∞
      (fun z : ℝ×SpaceModel=>(c30rTod5TrueADMEndH z.1*(P.b j z)^2) •
        P.γ j (c30rTod5CapNativeAngle L z)) O := (h.mul (bC.pow 2)).smul G
  delta a r g Z
  cases hk : P.kind (R.label j)
  · simp only [hk,smul_zero]
    exact ⟨cC.mul (h.div (q.pow 2) qn),h.div_const (v^2),scaledScreen,contDiffOn_const⟩
  · simp only [hk,one_smul]
    exact ⟨cC.mul (C.mul ((kC.mul bC).pow 2)),C.div_const (v^2),G,rC.smul Y⟩
  · simp only [hk,one_smul]
    exact ⟨cC.mul (C.mul (bC.pow 2)),(C.div (bC.pow 2) bn).div_const (v^2),G,
      rC.smul (Y.add (bC.smul W))⟩

private theorem cap_angular_weighted (j : T) (z : ℝ×SpaceModel)
    (hz : z∈c30rTod5CapSignedDomain (A:=A) (L:=L) (S₀:=S₀) j) :
    0<P.a j z ∧ 0<P.r j z ∧ (∀ u v,P.g j z u v=P.g j z v u) ∧
      ∀ u,u≠0→0<P.g j z u u := by
  have B := P.b_positive j z hz
  have C := sq_pos_of_pos (P.timeUnitsPos (R.label j))
  have V := sq_pos_of_pos (P.gapUnitsPos (R.label j))
  obtain ⟨H,Q,_,_⟩ := outer_scalar_data z.1 (P.paramPos z.1 hz.1)
  obtain ⟨c,gS,gP⟩ := P.positive j _ (signed_target_has_its_own_original_angle j hz)
  cases hk : P.kind (R.label j)
  · exact ⟨by simpa only [a,hk] using mul_pos C (div_pos H (sq_pos_of_pos Q)),
      by simpa only [r,hk] using div_pos H V,
      fun u v=>by simp only [g,hk,ContinuousLinearMap.smul_apply,smul_eq_mul,gS u v],
      fun u hu=>by
        simpa only [g,hk,ContinuousLinearMap.smul_apply,smul_eq_mul] using mul_pos (mul_pos H (sq_pos_of_pos B)) (gP u hu)⟩
  · have K := sq_pos_of_pos (mul_pos (P.κPos (R.label j) hk) B)
    exact ⟨by simpa only [a,hk] using mul_pos C (mul_pos c K),
      by simpa only [r,hk] using div_pos c V,
      by simpa only [g,hk,one_smul] using gS,
      by simpa only [g,hk,one_smul] using gP⟩
  · have B := sq_pos_of_pos B
    exact ⟨by simpa only [a,hk] using mul_pos C (mul_pos c B),
      by simpa only [r,hk] using div_pos (div_pos c B) V,
      by simpa only [g,hk,one_smul] using gS,
      by simpa only [g,hk,one_smul] using gP⟩

/-- All three caps on the same original double. The coefficient of the
signed radial column has exactly the squared physical change of units;
the rounded coefficient is never differentiated to obtain that column.
The entire angular drift transports as a vector, including the old
cylindrical term. This is the source of the literal model book used in
the full physical filling, not a second choice of model. -/
def producesIntrinsicCaps : C30RTod5IntrinsicCapFieldsOnTheActualRoster R S₀ where
  timeWeight := P.a
  radialWeight := P.r
  screen := P.g
  drift := P.Z
  smooth := P.seed_cap_smooth
  physical := P.cap_angular_weighted
  angularOverlap j k same s S x := by
    intro C y z Jy Kz _
    obtain ⟨φ,F,U⟩ := P.angularChange j k same
    refine ⟨φ,F,?_⟩
    let w : ℝ×SpaceModel := (s,y)
    let w' : ℝ×SpaceModel := (s,z)
    have flatJ : L.symm y=(x.val.1,(A.terminal j x.val.2).2) :=
      signed_room_reads_original_gap_and_angle j x
    have flatK : L.symm z=(x.val.1,(A.terminal k x.val.2).2) :=
      signed_room_reads_original_gap_and_angle k x
    have ownJ := signed_room_source_is_original_half_source j x Jy
    have ownK := signed_room_source_is_original_half_source k x Kz
    have lj : c30rTod5CapNativeAngle L w=(s,(A.terminal j x.val.2).2) := by
      simp only [c30rTod5CapNativeAngle,w,flatJ]
    have lk : c30rTod5CapNativeAngle L w'=(s,(A.terminal k x.val.2).2) := by
      simp only [c30rTod5CapNativeAngle,w',flatK]
    have el : P.ell j w=P.ell k w' := by
      simp only [ell,w,w',flatJ,flatK,same]
    have br : P.b j w=P.b k w' := by
      simp only [b,same,el]
    let Dφ := fderiv ℝ φ (L.symm y).2
    obtain ⟨Γ,γ,Y,W⟩ := U x.val.2 ⟨ownJ,ownK⟩ s S
    rw [←lj,←lk] at Γ γ Y W
    change P.a j w=P.a k w' ∧ P.r j w=P.r k w' ∧
      (∀ u v,P.g k w' (Dφ u) (Dφ v)=P.g j w u v) ∧ Dφ (P.Z j w)=P.Z k w'
    have H : w.1=w'.1 := rfl
    have dφ : Dφ=fderiv ℝ φ (c30rTod5CapNativeAngle L w).2 := rfl
    rw [dφ]
    constructor
    · simp only [a,same,H,Γ,br]
    constructor
    · simp only [r,same,H,Γ,br]
    constructor
    · intro u v
      simp only [g,same,H,br,ContinuousLinearMap.smul_apply,smul_eq_mul,γ u v]
    · cases hk : P.kind (R.label k) <;>
        simp only [Z,same,hk,smul_zero,map_zero,map_add,map_smul,Y,W,br]

end C30RTod5OriginalAngularCapSeed
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5OriginalAngularCapSeed.producesIntrinsicCaps
