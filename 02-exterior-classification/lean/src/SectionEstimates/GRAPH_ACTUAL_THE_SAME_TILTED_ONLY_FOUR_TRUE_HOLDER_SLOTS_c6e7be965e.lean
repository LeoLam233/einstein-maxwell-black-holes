import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_JOINT_UNIFORM_JET_LIMIT_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_SMOOTH_JETS_ENTER_EXACT_CORE_R4
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_REAL_FULL_JET_R9

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Extract a true C¹ tilted limit from the height and the three
original first derivatives alone. The exact first FTC relation
survives and proves that the limiting first slots are the
Fréchet derivative of the limiting height. No Hölder bound on
second derivatives is needed to recover the physical lapse. -/
theorem actualGraph_the_same_four_original_tilted_holder_slots_extract_one_C1_limit_and_its_true_exhaustion_subsequence
    (S : Set SpaceModel) (Sc : IsCompact S) (O : Opens SpaceModel) (SO : S⊆O)
    (α C : ℝ) (α₀ : 0<α) (C₀ : 0≤C)
    (u : ℕ→SpaceModel→ℝ) (uC : ∀ n,ContDiffOn ℝ 1 (u n) O)
    (hu : ∀ n,ActualGraphLocalScalarHolderBound S α C (u n))
    (hD : ∀ n i,ActualGraphLocalScalarHolderBound S α C (chartDirectional (endUnitAxis i) (u n))) :
    ∃ (r : ℕ→ℕ) (v : actualGraphHolderSubmodule S α) (dv : Ix3→actualGraphHolderSubmodule S α),
      StrictMono r∧
      (∀ x : S,Tendsto (fun n=>u (r n) x.val) atTop (𝓝 (v.val.1 x)))∧
      (∀ i (x : S),Tendsto (fun n=>chartDirectional (endUnitAxis i) (u (r n)) x.val) atTop (𝓝 ((dv i).val.1 x)))∧
      ∀ x∈interior S,HasFDerivAt (actualFillingHolderWriteValue α v)
        (actualGraphDerivativeAssemble (fun y i=>actualFillingHolderWriteValue α (dv i) y) x) x := by
  classical
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp Sc
  have pack (p : SpaceModel→ℝ) (pC : ContinuousOn p O) (hp : ActualGraphLocalScalarHolderBound S α C p) :
      ∃ b : S→ᵇℝ,∀ x : S,b x=p x.val := by
    let a : S→ℝ := fun x=>p x.val
    have aC : Continuous a := continuousOn_iff_continuous_domRestrict.mp (pC.mono SO)
    let b := actualGraphHolderBundle α a aC C C (fun x=>hp.1 _ x.property)
      (fun x y=>by
        change |p x.val-p y.val|≤C*dist x.val y.val^α
        simpa only [←dist_eq_norm] using hp.2 x.val x.property y.val y.property)
    exact ⟨b.val.1,fun x=>actualGraphHolderBundle_value α a aC C C _ _ x⟩
  have ud (n : ℕ) (i : Ix3) : ContinuousOn (chartDirectional (endUnitAxis i) (u n)) O := by
    change ContinuousOn (fun x=>(fderiv ℝ (u n) x) (endUnitAxis i)) O
    have d := (uC n).fderiv_of_isOpen O.isOpen (m:=0) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).continuous.comp_continuousOn d.continuousOn
  choose a aread using fun n=>pack (u n) (uC n).continuousOn (hu n)
  have packs (n : ℕ) (i : Ix3) :=
    pack (chartDirectional (endUnitAxis i) (u n)) (ud n i) (hD n i)
  choose b bread using packs
  let I := Unit⊕Ix3
  let f (n : ℕ) (i : I) : S→ᵇℝ := Sum.elim (fun _=>a n) (b n) i
  have F₀ (n : ℕ) (i : I) (x : S) : |f n i x|≤C := by
    cases i with
    | inl i =>
      change |a n x|≤C
      rw [aread]
      exact (hu n).1 _ x.property
    | inr i =>
      change |b n i x|≤C
      rw [bread]
      exact (hD n i).1 _ x.property
  have Fh (n : ℕ) (i : I) (x y : S) : |f n i x-f n i y|≤C*dist x y^α := by
    cases i with
    | inl i =>
      change |a n x-a n y|≤C*dist x.val y.val^α
      rw [aread,aread]
      simpa only [←dist_eq_norm] using (hu n).2 x.val x.property y.val y.property
    | inr i =>
      change |b n i x-b n i y|≤C*dist x.val y.val^α
      rw [bread,bread]
      simpa only [←dist_eq_norm] using (hD n i).2 x.val x.property y.val y.property
  obtain ⟨r,g,hr,hg,g₀,gH⟩ := actualFilling_same_finite_Holder_jet_subsequence f α α₀
    (fun _=>C) (fun _=>C₀) F₀ Fh
  let v₀ : I := .inl ()
  let vi (i : Ix3) : I := .inr i
  let eqH (i : I) : actualGraphHolderSubmodule S α :=
    actualGraphHolderBundle α (g i).toFun (g i).continuous C C (g₀ i) (gH i)
  have outH (i : I) : (eqH i).val.1=g i :=
    BoundedContinuousFunction.ext (fun x=>actualGraphHolderBundle_value α (g i) (g i).continuous C C _ _ x)
  let v := eqH v₀
  let dv (i : Ix3) := eqH (vi i)
  have ev (i : I) (x : S) : Tendsto (fun n=>f (r n) i x) atTop (𝓝 ((eqH i).val.1 x)) := by
    rw [outH]
    exact ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto (g i)).comp (hg i)
  have FTC (T : ActualFillingHolderAxisSegment S) :
      v.val.1 (T.path T.right)-v.val.1 (T.path T.left)=∫ t in T.left..T.right,(dv T.axis).val.1 (T.path t) := by
    dsimp only [v,dv]
    rw [outH,outH]
    apply actualFilling_uniform_chart_jet_limit_keeps_exact_axis_FTC T
      (fun n=>a (r n)) (fun n=>b (r n) T.axis) (g v₀) (g (vi T.axis)) (hg v₀) (hg (vi T.axis))
    intro n
    rw [aread,aread]
    exact actualFilling_chart_axis_FTC_reads_physical_jet T (u (r n))
      (fun x X=>((uC (r n)).contDiffAt (O.isOpen.mem_nhds (SO X))).differentiableAt one_ne_zero)
      (b (r n) T.axis) (b (r n) T.axis).continuous (bread (r n) T.axis)
  refine ⟨r,v,dv,hr,?_ ,?_ ,?_⟩
  · intro x
    simpa only [f,v₀,Sum.elim_inl,aread,v] using ev v₀ x
  · intro i x
    simpa only [f,vi,Sum.elim_inr,bread,dv] using ev (vi i) x
  · intro x X
    exact actualFilling_holder_full_derivative_from_written_axis_tests α α₀ v dv
      (fun y Y i=>actualFilling_holder_FTC_reads_one_true_axis_derivative α v (dv i) y Y i
        (fun T E=>by simpa only [E] using FTC T)) x X

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_same_four_original_tilted_holder_slots_extract_one_C1_limit_and_its_true_exhaustion_subsequence
