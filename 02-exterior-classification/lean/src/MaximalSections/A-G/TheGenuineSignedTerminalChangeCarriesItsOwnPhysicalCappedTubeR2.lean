import C30RTod5NativeFillingChartCocycleR2
import C30RTod5ActualSignedBothEndCapsR2
import C30RTod5TheLiteralFillingCentersItsOriginalCoreChartsR2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_INDUCED_POSITIVITY_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {B E I J : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : B→ℝ}

/-- The represented stationary change acts on the actual four
tangent columns, with untouched time and its written derivative
on the spatial triple. Invertibility is not needed for this read. -/
theorem c30rTod5_true_stationary_matrix_keeps_time_and_moves_only_the_native_spatial_columns
    (L : SpaceModel→L[ℝ]SpaceModel) (u : SpaceTimeModel) :
    actualAxisRepack (actualFillingHeightMatrixApply
      (actualFillingStationaryBlock (actualSpatialTransferMatrix L)) u)=
      ((actualAxisRepack u).1,L (actualAxisRepack u).2) := by
  apply Prod.ext
  · change ((actualFillingStationaryBlock (actualSpatialTransferMatrix L)).mulVec
      (fun i=>u i)) 0=u 0
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,actualFillingStationaryBlock,
      Fin.cases_zero,Fin.cases_succ,zero_mul,one_mul,Finset.sum_const_zero,add_zero]
  · apply PiLp.ext
    intro i
    change ((actualFillingStationaryBlock (actualSpatialTransferMatrix L)).mulVec
        (fun i=>u i)) i.succ=L (actualAxisRepack u).2 i
    rw [actualFilling_stationary_block_same_spatial_raise]
    exact congrFun (actual_spatial_transfer_vector L (actualAxisRepack u).2) i

theorem c30rTod5_true_written_pair_on_basis_columns
    (G : Matrix Ix4 Ix4 ℝ) (i j : Ix4) :
    actualFillingPair4 G (eAxis j) (eAxis i)=G i j := by
  classical
  change (∑ a : Ix4,(∑ b : Ix4,G a b*(if b=j then 1 else 0))*(if a=i then 1 else 0))=_
  simp [mul_ite]

def c30rTod5TrueSignedTubeColumns (L : (ℝ×E)≃L[ℝ]SpaceModel) (v : SpaceTimeModel) : ℝ×ℝ×E :=
  ((actualAxisRepack v).1,L.symm (actualAxisRepack v).2)

/-- Across a genuine signed terminal overlap, including the actual
join, the native derivative is exactly (dr,dφ). Differentiability of
φ at the given angle is obtained on an open three-dimensional room
by keeping the signed radius fixed, so no angle-boundary extension
is assumed. -/
theorem c30rTod5_the_actual_signed_collar_change_preserves_radial_column_and_uses_its_own_angular_derivative
    (A : ActualFillingOriginalInteriorAndTerminalCharts d I J E) (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (j k : J) (φ : E→E)
    (ang : ∀ b∈(A.terminal j).source∩(A.terminal k).source,
      (A.terminal k b).2=φ (A.terminal j b).2)
    (x : ActualFillingDouble d) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let i : ActualFillingWrittenDoubleIndex I J := .inr j
    let k' : ActualFillingWrittenDoubleIndex I J := .inr k
    x∈(C.chart i).source→x∈(C.chart k').source→
    let w := L.symm (C.chart i x)
    let P := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i k') (C.chart i x))
    DifferentiableAt ℝ φ w.2 ∧
      ∀ u : SpaceTimeModel,
        c30rTod5TrueSignedTubeColumns L (actualFillingHeightMatrixApply P u)=
          let v := c30rTod5TrueSignedTubeColumns L u
          (v.1,v.2.1,fderiv ℝ φ w.2 v.2.2) := by
  intro C i k' I K w P
  let y := C.chart i x
  let f := C.trueTransition i k'
  let S := C.trueTransitionDomain i k'
  have Y : y∈S := (C.true_transition_reads_the_same_point i k' x I K).1
  have Sg : ∀ᶠ z in 𝓝 y,z∈S := (C.true_transition_domain_open i k').mem_nhds Y
  let F (z : ℝ×E) : ℝ×E := L.symm (f (L z))
  let V (z : ℝ×E) : ℝ×E := (z.1,φ z.2)
  have loc : F =ᶠ[𝓝 w] V := by
    have W : Tendsto L (𝓝 w) (𝓝 y) := by
      change Tendsto L (𝓝 (L.symm y)) (𝓝 y)
      simpa only [L.apply_symm_apply] using
        (show ContinuousAt L (L.symm y) from L.continuous.continuousAt).tendsto
    filter_upwards [W.eventually Sg] with z Z
    have p : z∈(A.writtenDoubleChart i).target ∧
        (A.writtenDoubleChart i).symm z∈(A.writtenDoubleChart k').source := by
      have P : L z∈(C.chart i).target ∧ (C.chart i).symm (L z)∈(C.chart k').source := Z
      have a := (A.closedWrittenDoubleCover.repackNativeChart_target L i (L z)).mp P.1
      have b := P.2
      change (A.closedWrittenDoubleCover.repackNativeChart L i).symm (L z)∈
        (A.closedWrittenDoubleCover.repackNativeChart L k').source at b
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L k'] at b
      change (A.writtenDoubleChart i).symm (L.symm (L z))∈(A.writtenDoubleChart k').source at b
      rw [L.symm_apply_apply] at a b
      exact ⟨a,b⟩
    have g := actualFillingDouble_same_product_overlap d A.dnonneg
      (A.terminal j) (A.terminal k) (A.terminal_read j) (A.terminal_read k) φ ang p
    change L.symm (L (A.writtenDoubleChart k' ((A.writtenDoubleChart i).symm (L.symm (L z)))))=V z
    simp only [L.symm_apply_apply]
    exact g
  have fs : DifferentiableAt ℝ f y :=
    ((C.true_transition_smooth i k').contDiffAt Sg).differentiableAt (by simp)
  have Fd : DifferentiableAt ℝ F w := by
    have f' : DifferentiableAt ℝ f (L w) := by simpa only [w,y,L.apply_symm_apply] using fs
    exact L.symm.differentiable.differentiableAt.comp w (f'.comp w L.differentiable.differentiableAt)
  have Vd : DifferentiableAt ℝ V w := Fd.congr_of_eventuallyEq loc.symm
  let emb : E→ℝ×E := fun a=>(w.1,a)
  have ed₀ : DifferentiableAt ℝ (fun _ : E=>w.1) w.2 := by fun_prop
  have ed₁ : DifferentiableAt ℝ (fun a : E=>a) w.2 := differentiableAt_id
  have ed : DifferentiableAt ℝ emb w.2 := ed₀.prodMk ed₁
  have φd : DifferentiableAt ℝ φ w.2 := by
    have hit : emb w.2=w := Prod.ext rfl rfl
    have W : DifferentiableAt ℝ V (emb w.2) := hit.symm ▸ Vd
    have embV : DifferentiableAt ℝ (V∘emb) w.2 := W.comp w.2 ed
    have read : DifferentiableAt ℝ (Prod.snd : ℝ×E→E) ((V∘emb) w.2) := differentiableAt_snd
    have k := read.comp w.2 embV
    change DifferentiableAt ℝ φ w.2 at k
    exact k
  have native : ∀ v : ℝ×E,
      L.symm (fderiv ℝ f y (L v))=(v.1,fderiv ℝ φ w.2 v.2) := by
    intro v
    let Dφ := fderiv ℝ φ w.2
    let R := (ContinuousLinearMap.fst ℝ ℝ E).prod (Dφ.comp (ContinuousLinearMap.snd ℝ ℝ E))
    have vR : HasFDerivAt V R w :=
      (hasFDerivAt_fst (p:=w)).prodMk (φd.hasFDerivAt.comp w (hasFDerivAt_snd (p:=w)))
    have f' : HasFDerivAt f (fderiv ℝ f y) (L w) := by
      simpa only [w,y,L.apply_symm_apply] using fs.hasFDerivAt
    have fR : HasFDerivAt F
        (L.symm.toContinuousLinearMap.comp ((fderiv ℝ f y).comp L.toContinuousLinearMap)) w :=
      L.symm.toContinuousLinearMap.hasFDerivAt.comp w (f'.comp w L.toContinuousLinearMap.hasFDerivAt)
    have eq := (fR.fderiv.symm.trans (loc.fderiv_eq.trans vR.fderiv))
    exact DFunLike.congr_fun eq v
  refine ⟨φd,?_⟩
  intro u
  have R := c30rTod5_true_stationary_matrix_keeps_time_and_moves_only_the_native_spatial_columns (fderiv ℝ f y) u
  change actualAxisRepack (actualFillingHeightMatrixApply P u)=_ at R
  unfold c30rTod5TrueSignedTubeColumns
  rw [R]
  have e := native (L.symm (actualAxisRepack u).2)
  rw [L.apply_symm_apply] at e
  rw [e]

/-- Both written model tensors are evaluated at the actual same
signed collar point. The angular metric and the complete angular
shift are transported as physical fields by the true angular
change. Consequently the four-column congruence holds through the
join, not only on its positive side. The shared scalars are the
time and radial weights in their unchanged physical units, after
the same real positive rounding. -/
theorem c30rTod5_one_model_of_one_actual_terminal_label_obeys_its_native_signed_cocycle
    (A : ActualFillingOriginalInteriorAndTerminalCharts d I J E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (j k : J) (φ : E→E)
    (ang : ∀ b∈(A.terminal j).source∩(A.terminal k).source,
      (A.terminal k b).2=φ (A.terminal j b).2)
    (x : ActualFillingDouble d) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let i : ActualFillingWrittenDoubleIndex I J := .inr j
    let k' : ActualFillingWrittenDoubleIndex I J := .inr k
    x∈(C.chart i).source→x∈(C.chart k').source→
    let w := L.symm (C.chart i x)
    let Q := fderiv ℝ φ w.2
    let P := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i k') (C.chart i x))
    ∀ (a r : ℝ) (γ γ' : E→L[ℝ]E→L[ℝ]ℝ) (Z Z' : E)
        (G G' : Matrix Ix4 Ix4 ℝ),
      (∀ u v,γ' (Q u) (Q v)=γ u v)→Q Z=Z'→
      (∀ u v,actualFillingPair4 G u v=c30rTod5StationaryPhysicalCappedTube a r γ Z
        (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v))→
      (∀ u v,actualFillingPair4 G' u v=c30rTod5StationaryPhysicalCappedTube a r γ' Z'
        (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v))→
      G=P.transpose*G'*P := by
  intro C i k' I' K' w Q P a r γ γ' Z Z' G G' geo shift g g'
  have col : ∀ u : SpaceTimeModel,
      c30rTod5TrueSignedTubeColumns L (actualFillingHeightMatrixApply P u)=
        let v := c30rTod5TrueSignedTubeColumns L u
        (v.1,v.2.1,Q v.2.2) :=
    (c30rTod5_the_actual_signed_collar_change_preserves_radial_column_and_uses_its_own_angular_derivative
      A L j k φ ang x I' K').2
  have line (u : ℝ×ℝ×E) : Q u.2.2+u.1 • Z'=Q (u.2.2+u.1 • Z) := by
    rw [map_add,map_smul,shift]
  ext i' j'
  rw [←c30rTod5_true_written_pair_on_basis_columns G i' j',
    ←c30rTod5_true_written_pair_on_basis_columns (P.transpose*G'*P) i' j',
    actualFilling_matrix_pair_same_congruence,g,g',col,col]
  change
    -(a*(c30rTod5TrueSignedTubeColumns L (eAxis j')).1*(c30rTod5TrueSignedTubeColumns L (eAxis i')).1) +
      r*(c30rTod5TrueSignedTubeColumns L (eAxis j')).2.1*(c30rTod5TrueSignedTubeColumns L (eAxis i')).2.1 +
      γ ((c30rTod5TrueSignedTubeColumns L (eAxis j')).2.2+
          (c30rTod5TrueSignedTubeColumns L (eAxis j')).1 • Z)
        ((c30rTod5TrueSignedTubeColumns L (eAxis i')).2.2+
          (c30rTod5TrueSignedTubeColumns L (eAxis i')).1 • Z)=_ 
  simp only [c30rTod5StationaryPhysicalCappedTube,Prod.fst,Prod.snd,line,geo]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_signed_collar_change_preserves_radial_column_and_uses_its_own_angular_derivative
#print axioms EMClassification.Tod4.c30rTod5_one_model_of_one_actual_terminal_label_obeys_its_native_signed_cocycle
