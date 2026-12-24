import C30RTod5TheRegisteredOriginalCollarGeometryAndEndModelsProduceTheWholePhysicalDoubleR4
import C30RTod5OriginalADMCollarDeterminesItsOwnLorentzFrameR2
import C30RTod5TheTrueOuterHarmonicCapKeepsItsOriginalRadiusDifferentialAndJoinsBothCopiesR5

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem c30rTod5_written_spatial_column_expansion (w : SpaceModel) :
    (∑ i : Ix3,w i • endUnitAxis i)=w := by
  simpa only [endUnitAxis_basis,EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun Ix3 ℝ).sum_repr w

private theorem c30rTod5_the_physical_collar_linear_column_expansion
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (P : (ℝ×E)→L[ℝ]F) (x : SpaceModel) :
    P (L.symm x)=∑ i : Ix3,x i • P (L.symm (endUnitAxis i)) := by
  conv_lhs => rw [←c30rTod5_written_spatial_column_expansion x]
  rw [map_sum,map_sum]
  simp only [map_smul]

def c30rTod5ActualSignedTubeSpatial
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (r : ℝ) (γ : E→L[ℝ]E→L[ℝ]ℝ) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>
    let u := L.symm (endUnitAxis i)
    let v := L.symm (endUnitAxis j)
    r*v.1*u.1+γ v.2 u.2

def c30rTod5ActualSignedTubeMatrix
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (a r : ℝ) (γ : E→L[ℝ]E→L[ℝ]ℝ) (Z : E) : Matrix Ix4 Ix4 ℝ :=
  actualFillingADMShiftMatrix (c30rTod5ActualTimeSpatialBlock (-a) (c30rTod5ActualSignedTubeSpatial L r γ))
    (fun i=>(L (0,Z)) i) 1

private theorem c30rTod5_both_true_written_tube_spatial_columns_read_the_same_intrinsic_pair
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (r : ℝ) (γ : E→L[ℝ]E→L[ℝ]ℝ)
    (S : ∀ u v,γ u v=γ v u) (x y : SpaceModel) :
    (∑ i : Ix3,(∑ j : Ix3,c30rTod5ActualSignedTubeSpatial L r γ i j*x j)*y i)=
      r*(L.symm x).1*(L.symm y).1+γ (L.symm x).2 (L.symm y).2 := by
  let R (i : Ix3) := (L.symm (endUnitAxis i)).1
  let Y (i : Ix3) := (L.symm (endUnitAxis i)).2
  have Rw (w : SpaceModel) : (L.symm w).1=∑ i : Ix3,w i*R i := by
    have e := c30rTod5_the_physical_collar_linear_column_expansion L (ContinuousLinearMap.fst ℝ ℝ E) w
    change (L.symm w).1=∑ i : Ix3,w i*R i at e
    exact e
  have Yw (w : SpaceModel) : (L.symm w).2=∑ i : Ix3,w i • Y i :=
    c30rTod5_the_physical_collar_linear_column_expansion L (ContinuousLinearMap.snd ℝ ℝ E) w
  have A (i : Ix3) : r*(∑ j : Ix3,x j*R j)*(y i*R i)=
      ∑ j : Ix3,r*R j*R i*x j*y i := by
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _=>by ring)
  have B (i : Ix3) : γ (y i • Y i) (∑ j : Ix3,x j • Y j)=
      ∑ j : Ix3,γ (Y j) (Y i)*x j*y i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [S (Y i) (Y j)]
    ring

  have radial : r*(∑ j : Ix3,x j*R j)*(∑ i : Ix3,y i*R i)=
      ∑ i : Ix3,r*(∑ j : Ix3,x j*R j)*(y i*R i) := by
    rw [Finset.mul_sum]
  have angular : γ (∑ j : Ix3,x j • Y j) (∑ i : Ix3,y i • Y i)=
      ∑ i : Ix3,γ (y i • Y i) (∑ j : Ix3,x j • Y j) := by
    let X : E := ∑ j : Ix3,x j • Y j
    change γ X (∑ i : Ix3,y i • Y i)=∑ i : Ix3,γ (y i • Y i) X
    calc
      _ = γ (∑ i : Ix3,y i • Y i) X := S _ _
      _ = (∑ i : Ix3,γ (y i • Y i)) X := congrArg (fun P : E→L[ℝ]ℝ=>P X)
        (map_sum γ (fun i : Ix3=>y i • Y i) Finset.univ)
      _ = _ := by rw [_root_.sum_apply]
  rw [Rw x,Rw y,Yw x,Yw y,radial,angular,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [A i,B i,←Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change ((r*R j*R i+γ (Y j) (Y i))*x j)*y i=_
  ring

/-- One literal physical model tensor written in its actual stationary
collar frame. Positivity is on the original spatial vectors, and its
inverse time price is exactly minus the reciprocal squared lapse.
The model still pairs both physical angular shifts and does not
alter the radial differential when the coefficient radius is rounded. -/
theorem c30rTod5_one_capped_physical_end_writes_its_own_temporal_four_by_four_model
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (a r : ℝ)
    (a₀ : 0<a) (r₀ : 0<r) (γ : E→L[ℝ]E→L[ℝ]ℝ)
    (S : ∀ u v,γ u v=γ v u) (P : ∀ u,u≠0→0<γ u u) (Z : E) :
    let G := c30rTod5ActualSignedTubeMatrix L a r γ Z
    C30RTod5WrittenTemporalTensor G ∧ (G⁻¹) 0 0= -1/a ∧
      ∀ u v,actualFillingPair4 G u v=c30rTod5StationaryPhysicalCappedTube a r γ Z
        (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v) := by
  intro G
  let h := c30rTod5ActualSignedTubeSpatial L r γ
  let z : Ix3→ℝ := fun i=>(L (0,Z)) i
  let D := c30rTod5ActualTimeSpatialBlock (-a) h
  let J := actualFillingADMShear z 1
  have Hs : h.transpose=h := by
    ext i j
    change r*(L.symm (endUnitAxis i)).1*(L.symm (endUnitAxis j)).1+
      γ (L.symm (endUnitAxis i)).2 (L.symm (endUnitAxis j)).2=
      r*(L.symm (endUnitAxis j)).1*(L.symm (endUnitAxis i)).1+
      γ (L.symm (endUnitAxis j)).2 (L.symm (endUnitAxis i)).2
    rw [S (L.symm (endUnitAxis i)).2]
    ring
  have Hp (w : Ix3→ℝ) (W : w≠0) : 0<spinPhysicalQuadratic h w := by
    let x : SpaceModel := WithLp.toLp 2 w
    let p := L.symm x
    have N : p≠0 := by
      intro e
      apply W
      have X : x=0 := L.symm.injective (e.trans (map_zero L.symm).symm)
      funext i
      exact congrArg (fun v : SpaceModel=>v i) X
    have q := c30rTod5_both_true_written_tube_spatial_columns_read_the_same_intrinsic_pair L r γ S x x
    have wq : spinPhysicalQuadratic h w=r*p.1*p.1+γ p.2 p.2 := by
      rw [←q]
      unfold spinPhysicalQuadratic
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _=>by
        change h i j*w i*w j=(h i j*w j)*w i
        ring)
    rw [wq]
    by_cases A : p.1=0
    · have B : p.2≠0 := fun B=>N (Prod.ext A B)
      simpa only [A,mul_zero,zero_add] using P p.2 B
    · have B : 0≤γ p.2 p.2 := by
        by_cases e : p.2=0
        · simp [e]
        · exact (P p.2 e).le
      rw [mul_assoc]
      exact add_pos_of_pos_of_nonneg (mul_pos r₀ (mul_self_pos.mpr A)) B
  obtain ⟨det,sym,inv,frame⟩ :=
    c30rTod5_positive_ADM_collar_slots_supply_the_original_tensor_its_exact_Lorentz_frame a h z 1 a₀ Hs Hp
  change G.det<0 at det
  change G.transpose=G at sym
  change (G⁻¹) 0 0= -1/a at inv
  refine ⟨⟨⟨det,sym,frame⟩,inv.trans_lt (div_neg_of_neg_of_pos (by norm_num) a₀)⟩,inv,?_⟩
  have Jform : J=1+rankTerm (actualFillingADMSpatialShift z) actualFillingADMTimeCovector := by
    simp only [J,actualFillingADMShear,actualRankA,one_mul,div_one]
  have Jread (u : SpaceTimeModel) (i : Ix4) :
      (J.mulVec (fun j=>u j)) i=u i+actualFillingADMSpatialShift z i*u 0 := by
    rw [Jform,Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply]
    congr 1
    change (∑ j : Ix4,rankTerm (actualFillingADMSpatialShift z) actualFillingADMTimeCovector i j*u j)=_
    rw [Fin.sum_univ_succ]
    simp only [rankTerm_slot,actualFillingADMTimeCovector,Fin.cases_zero,Fin.cases_succ,
      mul_one,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  have act (u : SpaceTimeModel) : actualAxisRepack (actualFillingHeightMatrixApply J u)=
      ((actualAxisRepack u).1,(actualAxisRepack u).2+(actualAxisRepack u).1 • L (0,Z)) := by
    apply Prod.ext
    · change (J.mulVec (fun i=>u i)) 0=u 0
      rw [Jread]
      simp only [actualFillingADMSpatialShift,Fin.cases_zero,zero_mul,add_zero]
    · apply PiLp.ext
      intro i
      change (J.mulVec (fun j=>u j)) i.succ=u i.succ+u 0*z i
      rw [Jread]
      exact congrArg (fun t : ℝ=>u i.succ+t) (mul_comm (z i) (u 0))
  have block (u v : SpaceTimeModel) :
      actualFillingPair4 D u v=
        -(a*(actualAxisRepack u).1*(actualAxisRepack v).1)+
          r*(L.symm (actualAxisRepack u).2).1*(L.symm (actualAxisRepack v).2).1+
            γ (L.symm (actualAxisRepack u).2).2 (L.symm (actualAxisRepack v).2).2 := by
    unfold actualFillingPair4
    rw [Fin.sum_univ_succ]
    have time : (∑ j : Ix4,D 0 j*u j)=(-a)*u 0 := by
      rw [Fin.sum_univ_succ]
      simp [D,c30rTod5ActualTimeSpatialBlock]
    have space (i : Ix3) : (∑ j : Ix4,D i.succ j*u j)=∑ j : Ix3,h i j*u j.succ := by
      rw [Fin.sum_univ_succ]
      simp [D,c30rTod5ActualTimeSpatialBlock]
    simp only [time,space,neg_mul]
    rw [show (∑ i : Ix3,(∑ j : Ix3,h i j*u j.succ)*v i.succ)=
      r*(L.symm (actualAxisRepack u).2).1*(L.symm (actualAxisRepack v).2).1+
        γ (L.symm (actualAxisRepack u).2).2 (L.symm (actualAxisRepack v).2).2 from
      c30rTod5_both_true_written_tube_spatial_columns_read_the_same_intrinsic_pair
        L r γ S (actualAxisRepack u).2 (actualAxisRepack v).2]
    have u0 : (actualAxisRepack u).1=u 0 := rfl
    have v0 : (actualAxisRepack v).1=v 0 := rfl
    rw [u0,v0] <;> ring
  intro u v
  change actualFillingPair4 (1 • (J.transpose*D*J)) u v=_
  have moved (w : SpaceTimeModel) :
      L.symm ((actualAxisRepack w).2+(actualAxisRepack w).1 • L (0,Z)) =
        ((L.symm (actualAxisRepack w).2).1,
          (L.symm (actualAxisRepack w).2).2+(actualAxisRepack w).1 • Z) := by
    rw [map_add,map_smul,L.symm_apply_apply]
    apply Prod.ext
    · change (L.symm (actualAxisRepack w).2).1+(actualAxisRepack w).1*0=_
      rw [mul_zero,add_zero]
    · rfl
  rw [one_smul,actualFilling_matrix_pair_same_congruence,block,act u,act v]
  simp only [moved,c30rTod5StationaryPhysicalCappedTube,c30rTod5TrueSignedTubeColumns]

/-- The original harmonic-end cap is not an extra array model. Its actual
four-dimensional frame writes the original harmonic outer tensor, in
both slots, with the unrounded physical radial derivative. -/
theorem c30rTod5_the_actual_harmonic_cap_is_the_physical_tensor_written_in_its_own_signed_collar
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (s R x : ℝ) (sP : 0<s) (RP : 0<R)
    (xd : 0<3*R-|x|) (γ : E→L[ℝ]E→L[ℝ]ℝ)
    (γS : ∀ u v,γ u v=γ v u) (γP : ∀ u,u≠0→0<γ u u) :
    let H := c30rTod5TrueADMEndH s
    let Q := c30rTod5TrueADMEndQ s
    let r := 3*R-|x|
    let b := c30rTod5TrueOuterRadius R r
    let K := c30rTod5ActualSignedTubeMatrix L (H/Q^2) H ((H*b^2) • γ) 0
    C30RTod5WrittenTemporalTensor K ∧ (K⁻¹) 0 0= -(Q^2/H) ∧
      ∀ u v,actualFillingPair4 K u v=c30rTod5TrueHarmonicOuterCap s R r γ
        (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v) := by
  intro H Q r b K
  obtain ⟨h,q,_⟩ := 
    c30rTod5_the_true_outer_cap_has_its_exact_flat_transition_signed_seam_and_both_real_radial_directions s R sP RP γ γP
  have bp : 0<b :=
    (c30rTod5_actual_harmonic_outer_radius_has_its_exact_native_and_terminal_regions R RP).2.1 r xd
  let G := (H*b^2) • γ
  have Gs : ∀ u v,G u v=G v u := by
    intro u v
    dsimp only [G]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [γS u v]
  have Gp : ∀ u,u≠0→0<G u u := by
    intro u un
    dsimp only [G]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact mul_pos (mul_pos h (sq_pos_of_pos bp)) (γP u un)
  have book := c30rTod5_one_capped_physical_end_writes_its_own_temporal_four_by_four_model L
    (H/Q^2) H (div_pos h (sq_pos_of_pos q)) h G Gs Gp (0:E)
  refine ⟨book.1,?_,?_⟩
  · calc
      (K⁻¹) 0 0 = -1/(H/Q^2) := book.2.1
      _ = -(Q^2/H) := by field_simp [h.ne',q.ne'] <;> ring
  · intro u v
    have e := book.2.2 u v
    change actualFillingPair4 K u v=_ at e
    rw [e]
    unfold c30rTod5StationaryPhysicalCappedTube c30rTod5TrueHarmonicOuterCap
    simp only [smul_zero,add_zero,G,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change _ = -(H/Q^2)*(c30rTod5TrueSignedTubeColumns L u).1*(c30rTod5TrueSignedTubeColumns L v).1+
      H*((c30rTod5TrueSignedTubeColumns L u).2.1*(c30rTod5TrueSignedTubeColumns L v).2.1+
      b^2*γ (c30rTod5TrueSignedTubeColumns L u).2.2 (c30rTod5TrueSignedTubeColumns L v).2.2)
    ring

/-- The two actual inner cap models use the same written construction.
The co-rotating angular correction is retained only on the cylindrical
branch. The tensor, its inverse time slot and the original radial legs
all belong to this one signed chart. -/
theorem c30rTod5_both_actual_inner_caps_are_their_own_physical_written_tensor_on_the_signed_room
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (cyl : Bool) (ε C κ x : ℝ)
    (εP : 0<ε) (CP : 0<C) (κP : 0<κ)
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (γS : ∀ u v,γ u v=γ v u)
    (γP : ∀ u,u≠0→0<γ u u) (Y W : E) :
    let b := c30rTod5PhysicalSignedEndRadius ε x
    let a := if cyl then C*b^2 else C*(κ*b)^2
    let r := if cyl then C/b^2 else C
    let Z := if cyl then Y+b • W else Y
    let K := c30rTod5ActualSignedTubeMatrix L a r γ Z
    C30RTod5WrittenTemporalTensor K ∧ (K⁻¹) 0 0= -1/a ∧
      ∀ u v,actualFillingPair4 K u v=c30rTod5ActualInnerCappedTensor cyl C κ b γ Y W
        (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v) := by
  intro b a r Z K
  obtain ⟨_,_,_,_,_,bpos,_⟩ := 
    c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units ε εP
  have bp : 0<b := bpos x
  have ap : 0<a := by
    cases cyl <;> dsimp [a]
    · exact mul_pos CP (sq_pos_of_pos (mul_pos κP bp))
    · exact mul_pos CP (sq_pos_of_pos bp)
  have rp : 0<r := by
    cases cyl <;> dsimp [r]
    · exact CP
    · exact div_pos CP (sq_pos_of_pos bp)
  have book := c30rTod5_one_capped_physical_end_writes_its_own_temporal_four_by_four_model L a r ap rp γ γS γP Z
  refine ⟨book.1,book.2.1,?_⟩
  intro u v
  have e := book.2.2 u v
  change actualFillingPair4 K u v=_ at e
  rw [e]
  cases cyl <;> rfl


variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T N : Type*} [Fintype N]
variable {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
variable {L : (ℝ×E)≃L[ℝ]SpaceModel} {S₀ : Set ℝ}

/-- Physical model data in the very same signed terminal charts of
the actual finite roster. The coefficient fields can be sampled at
the rounded radius, but their tensor will act on the original
radial differential. Required overlap is exclusively the intrinsic
angular change, symmetry, and actual invariant scalar weights. -/
structure C30RTod5IntrinsicCapFieldsOnTheActualRoster
    (R : C30RTod5ActualSameTruncationShellRoster A L N) (S₀ : Set ℝ) where
  timeWeight : T→ℝ×SpaceModel→ℝ
  radialWeight : T→ℝ×SpaceModel→ℝ
  screen : T→ℝ×SpaceModel→E→L[ℝ]E→L[ℝ]ℝ
  drift : T→ℝ×SpaceModel→E
  smooth : ∀ j,
    let C := A.closedWrittenDoubleCover.repackNative L
    let O := S₀×ˢ(C.chart (.inr j)).target
    ContDiffOn ℝ ∞ (timeWeight j) O ∧ ContDiffOn ℝ ∞ (radialWeight j) O ∧
      ContDiffOn ℝ ∞ (screen j) O ∧ ContDiffOn ℝ ∞ (drift j) O
  physical : ∀ j,
    let C := A.closedWrittenDoubleCover.repackNative L
    ∀ w∈S₀×ˢ(C.chart (.inr j)).target,
      0<timeWeight j w ∧ 0<radialWeight j w ∧
      (∀ u v,screen j w u v=screen j w v u) ∧
      (∀ u,u≠0→0<screen j w u u)
  angularOverlap : ∀ j k,R.label j=R.label k→∀ s∈S₀,∀ x : ActualFillingDouble d,
    let C := A.closedWrittenDoubleCover.repackNative L
    let y := C.chart (.inr j) x
    let z := C.chart (.inr k) x
    x∈(C.chart (.inr j)).source→x∈(C.chart (.inr k)).source→
    x.val.2∈R.side (R.label j)→
      ∃ φ : E→E,
        (∀ u∈(A.terminal j).source∩(A.terminal k).source,
          (A.terminal k u).2=φ (A.terminal j u).2) ∧
        let P := fderiv ℝ φ (L.symm y).2
        timeWeight j (s,y)=timeWeight k (s,z) ∧ radialWeight j (s,y)=radialWeight k (s,z) ∧
        (∀ u v,screen k (s,z) (P u) (P v)=screen j (s,y) u v) ∧ P (drift j (s,y))=drift k (s,z)

namespace C30RTod5IntrinsicCapFieldsOnTheActualRoster

variable {R : C30RTod5ActualSameTruncationShellRoster A L N}

def writtenModel (P : C30RTod5IntrinsicCapFieldsOnTheActualRoster R S₀) (j : T) (s : ℝ) (y : SpaceModel) :
    Matrix Ix4 Ix4 ℝ :=
  c30rTod5ActualSignedTubeMatrix L (P.timeWeight j (s,y)) (P.radialWeight j (s,y))
    (P.screen j (s,y)) (P.drift j (s,y))

theorem actualModelRead (P : C30RTod5IntrinsicCapFieldsOnTheActualRoster R S₀) (j : T) (s : ℝ) (y : SpaceModel)
    (S : s∈S₀) (Y : y∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target) :
    C30RTod5WrittenTemporalTensor (P.writtenModel j s y) ∧
    ∀ u v,actualFillingPair4 (P.writtenModel j s y) u v=
      c30rTod5StationaryPhysicalCappedTube (P.timeWeight j (s,y)) (P.radialWeight j (s,y))
        (P.screen j (s,y)) (P.drift j (s,y)) (c30rTod5TrueSignedTubeColumns L u)
        (c30rTod5TrueSignedTubeColumns L v) := by
  obtain ⟨a,r,b,c⟩ := P.physical j (s,y) ⟨S,Y⟩
  have W := c30rTod5_one_capped_physical_end_writes_its_own_temporal_four_by_four_model
    L (P.timeWeight j (s,y)) (P.radialWeight j (s,y)) a r (P.screen j (s,y)) b c (P.drift j (s,y))
  exact ⟨W.1,W.2.2⟩

theorem actualModelSmooth (P : C30RTod5IntrinsicCapFieldsOnTheActualRoster R S₀) (j : T) (i k : Ix4) :
    let C := A.closedWrittenDoubleCover.repackNative L
    ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>P.writtenModel j z.1 z.2 i k) (S₀×ˢ(C.chart (.inr j)).target) := by
  intro C
  let O := S₀×ˢ(C.chart (.inr j)).target
  let u := c30rTod5TrueSignedTubeColumns L (eAxis k)
  let v := c30rTod5TrueSignedTubeColumns L (eAxis i)
  obtain ⟨a,r,b,d⟩ := P.smooth j
  have U : ContDiffOn ℝ ∞ (fun w=>u.2.2+u.1 • P.drift j w) O :=
    contDiffOn_const.add ((contDiffOn_const (c:=u.1)).smul d)
  have V : ContDiffOn ℝ ∞ (fun w=>v.2.2+v.1 • P.drift j w) O :=
    contDiffOn_const.add ((contDiffOn_const (c:=v.1)).smul d)
  have S : ContDiffOn ℝ ∞
      (fun w=>c30rTod5StationaryPhysicalCappedTube (P.timeWeight j w) (P.radialWeight j w)
        (P.screen j w) (P.drift j w) u v) O :=
    (((a.mul contDiffOn_const).mul contDiffOn_const).neg.add
      ((r.mul contDiffOn_const).mul contDiffOn_const)).add ((b.clm_apply U).clm_apply V)
  apply S.congr
  intro w W
  exact (c30rTod5_true_written_pair_on_basis_columns (P.writtenModel j w.1 w.2) i k).symm.trans
    ((P.actualModelRead j w.1 w.2 W.1 W.2).2 (eAxis k) (eAxis i))

/-- This is the selected model producer for the actual whole
physical filling. The model and its three properties are not
additional data: they are the written tensors of the supplied
original angular metric, full angular drift and the two positive
physical stationary weights. All old core and cutoff data remain
on the same literal double and original product. -/
def toOriginalEndModelBook
    (P : C30RTod5IntrinsicCapFieldsOnTheActualRoster R S₀)
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (native : letI := H.actualOrbitChartedSpace; ∀ p x,x∈(A.core p).source→
      x.val∈(extChartAt CutModel p).source ∧ L (A.core p x)=(extChartAt CutModel p) x.val)
    (enter : letI := H.actualOrbitChartedSpace; ∀ p (x : K),0<d x→
      x.val∈(extChartAt CutModel p).source→x∈(A.core p).source)
    (time : M→ℝ) (ts : ContMDiffOn STModel RModel ∞ time H.outside)
    (tr : ∀ t q,time (D.product (t,q)).val=t)
    (tf : ∀ (q : H.actualOutsideOpen) v,FutureCausal H.g H.timeDirection q.val v→
      0<actualStationaryRealTangent (mfderiv STModel RModel time q.val v))
    (one : (1:ℝ)∈S₀) (band : S₀⊆Icc (0:ℝ) 1)
    (norm : ∀ s∈S₀,s=1 ∨ ∀ q : K,c30rOriginalF H (D.product (0,q.val)).val<1)
    (price : ∀ l (q : K),q∈R.side l→R.lo l/2<d q→d q<R.hiOpen l→∀ s∈S₀,
      let f := c30rOriginalF H (D.product (0,q.val)).val
      let b := c30rTod5OriginalTrueOrbitInverseClock D q.val
      s=1 ∨
        ((∃ lambdaMax : ℝ,c30rSourceLambda s≤lambdaMax ∧ lambdaMax<1 ∧
          1-(1-lambdaMax)^2/4≤f ∧ b≤ -1+(1-lambdaMax)^2/4) ∨
        (∃ C : ℝ,0≤C ∧ -C≤f ∧ b≤ -(3+C)))) :
    C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀ where
  native := native
  nativeEnter := enter
  time := time
  timeSmooth := ts
  timeRead := tr
  timeFuture := tf
  one := one
  band := band
  norm := norm
  endClock := price
  model := P.writtenModel
  modelSmooth := P.actualModelSmooth
  modelTemporal j s S x X _ :=
    (P.actualModelRead j s _ S (((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).map_source X)).1
  angular j k jk s S x := by
    intro C y z Xj Xk side
    obtain ⟨φ,Φ,a,r,g,Z⟩ := P.angularOverlap j k jk s S x Xj Xk side
    let a₀ := P.timeWeight j (s,y)
    let r₀ := P.radialWeight j (s,y)
    refine ⟨φ,Φ,a₀,r₀,P.screen j (s,y),P.screen k (s,z),P.drift j (s,y),P.drift k (s,z),g,Z,?_,?_⟩
    · exact (P.actualModelRead j s y S ((C.chart (.inr j)).map_source Xj)).2
    · intro u v
      change actualFillingPair4 (P.writtenModel k s z) u v=_
      rw [show a₀=P.timeWeight k (s,z) from a,show r₀=P.radialWeight k (s,z) from r]
      exact (P.actualModelRead k s z S ((C.chart (.inr k)).map_source Xk)).2 u v

end C30RTod5IntrinsicCapFieldsOnTheActualRoster
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_capped_physical_end_writes_its_own_temporal_four_by_four_model
#print axioms EMClassification.Tod4.C30RTod5IntrinsicCapFieldsOnTheActualRoster.toOriginalEndModelBook
#print axioms EMClassification.Tod4.c30rTod5_the_actual_harmonic_cap_is_the_physical_tensor_written_in_its_own_signed_collar
#print axioms EMClassification.Tod4.c30rTod5_both_actual_inner_caps_are_their_own_physical_written_tensor_on_the_signed_room
