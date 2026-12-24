import TOD4_TOD5_S1_ACTUAL_ANY_TRUE_NORMALIZED_VERTICAL_HAS_ITS_OWN_SPACELIKE_NATIVE_TRANSVERSE_SCREEN_R2
import TOD4_TOD5_S1_ACTUAL_TRUE_TEMPORAL_VERTICAL_PRODUCT_RETAINS_ITS_NATIVE_INVERSE_SMOOTHNESS_AND_ACTUAL_INVERTIBLE_DERIVATIVE
import TOD4_TOD5_S1_ACTUAL_EXACT_FIRST_CLOCK_SHEAR_RETAINS_THE_SAME_NATIVE_PRODUCT_INVERSE_AND_GENUINE_FULL_JET_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3600000 in
/-- The actual first time is the first coordinate of a true smooth
physical product. Its time derivative is the same normalized
original observer throughout the whole room. This supplies the
actual local ODE, not merely equality of its clock values. -/
theorem ClassificationInput.actualS1_first_true_temporal_clock_builds_its_genuine_product_with_original_vertical_and_full_center_jet
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (U : Set SpaceTimeModel)
    (Uo : IsOpen U) (UT : U⊆(extChartAt STModel p).target)
    (q : SpaceTimeModel) (Q : q∈U) (a : Cov2)
    (τ : SpaceTimeModel→ℝ) (τS : ContDiffOn ℝ ∞ τ U)
    (W : SpaceTimeModel→SpaceTimeModel) (WS : ContDiffOn ℝ ∞ W U) :
    let g := coordTensor H.g p
    let Z := fun z=>(fderiv ℝ τ z (W z))⁻¹•W z
    (∀ z∈U,chartB g z (W z) (W z)<0) →
    (∀ z∈U,∀ w≠(0:SpaceTimeModel),0<chartB a z w w) →
    (∀ z∈U,∀ u : SpaceTimeModel,chartB a z u u=1→chartB g z u u≤0→
      chartB g z u (W z)≤0→(1/2:ℝ)≤fderiv ℝ τ z u) →
    ∃ F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel,
      (τ q,0)∈F.source ∧ F (τ q,0)=q ∧ F.target⊆U ∧
      ContDiffAt ℝ ∞ F.symm q ∧
      (∃ L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel,HasFDerivAt F L.toContinuousLinearMap (τ q,0)) ∧
      ∀ x∈F.source,τ (F x)=x.1 ∧ ContDiffAt ℝ ∞ F x ∧
        HasDerivAt (fun t=>F (t,x.2)) (Z (F x)) x.1 := by
  intro g Z time pos mar
  obtain ⟨A,b,Φ,Ao,qA,b0,AU,ΦS,zero,run⟩ :=
    actualS1_original_temporal_half_margin_produces_short_true_vertical_flow_with_its_exact_clock
      g a U Uo q Q τ τS W WS time pos mar
  have bt : (0:ℝ)∈Icc (-b) b := ⟨neg_nonpos.mpr b0.le,b0.le⟩
  obtain ⟨_,D,_,vt,_⟩ := run q qA 0 bt
  rw [zero q qA] at D vt
  obtain ⟨J,Ji,Jv,_⟩ :=
    H.actualS1_any_original_true_timelike_vertical_owns_a_native_spacelike_transverse_screen
      p q (Z q) (UT Q) vt
  let f (y : SpaceModel) := q+J y
  have fC : Continuous f := continuous_const.add J.continuous
  have fS : ContDiffAt ℝ ∞ f (0:SpaceModel) := contDiffAt_const.add J.contDiff.contDiffAt
  have f0 : f 0=q := by simp [f]
  have fD : HasFDerivAt f J (0:SpaceModel) :=
    J.hasFDerivAt.const_add q
  let B := A×ˢIoo (-b) b
  have Bo : IsOpen B := Ao.prod isOpen_Ioo
  have pB : (f 0,0)∈B := ⟨f0.symm ▸ qA,neg_lt_zero.mpr b0,b0⟩
  have S : ContDiffAt ℝ ∞ Φ (f 0,0) := ΦS.contDiffAt (Bo.mem_nhds pB)
  have nzero : (fun x=>Φ (x,(0:ℝ)))=ᶠ[𝓝 (f 0)] id :=
    (Ao.eventually_mem pB.1).mono (fun x X=>zero x X)
  have V : HasDerivAt (fun t=>Φ (f 0,t)) (Z q) 0 := by rwa [f0]
  have clk (x : SpaceTimeModel×ℝ) (X : x∈B) : τ (Φ x)=τ x.1+x.2 :=
    (run x.1 X.1 x.2 (Ioo_subset_Icc_self X.2)).2.2.1
  obtain ⟨E,qE,_,read,ES,_,c,cD⟩ := actualS1_true_vertical_product_has_smooth_native_inverse_and_invertible_derivative
    Φ f 0 τ (Z q) S fS nzero V J fD Ji Jv B Bo pB clk
  let S₁ := f ⁻¹' A
  have S₁o : IsOpen S₁ := Ao.preimage fC
  have S₁q : (0:SpaceModel)∈S₁ := pB.1
  have Cτ : ContDiffOn ℝ ∞ (τ∘f) S₁ :=
    τS.comp (by exact (contDiff_const.add J.contDiff).contDiffOn) (fun _ X=>AU X)
  obtain ⟨F₀,F₀q,_,read₀,_,FSI,L,LD⟩ :=
    actualS1_same_exact_temporal_clock_retains_the_native_product_invertible_jet_and_smooth_inverse
      E Φ f τ S₁ S₁o 0 S₁q Cτ qE ES c cD read
  have E₀ : E (0,0)=q := by
    rw [(read (0,0) qE).1,f0,zero q qA]
  let A' : Set (ℝ×SpaceModel) := Prod.snd ⁻¹' S₁
  have A'o : IsOpen A' := S₁o.preimage continuous_snd
  let P (x : ℝ×SpaceModel) := (f x.2,x.1-τ (f x.2))
  have PD : ContDiffOn ℝ ∞ P A' :=
    ((contDiff_const.add J.contDiff).comp contDiff_snd).contDiffOn.prodMk
      (contDiff_fst.contDiffOn.sub (Cτ.comp contDiff_snd.contDiffOn (fun _ h=>h)))
  let D' := A'∩P ⁻¹' B
  have D'o : IsOpen D' := PD.continuousOn.isOpen_inter_preimage A'o Bo
  have F₀Q : (τ q,(0:SpaceModel))∈F₀.source := by rwa [f0] at F₀q
  have D'q : (τ q,(0:SpaceModel))∈D' := by
    refine ⟨S₁q,?_⟩
    change (f 0,τ q-τ (f 0))∈B
    rw [f0,sub_self]
    exact ⟨qA,neg_lt_zero.mpr b0,b0⟩
  let F := F₀.restrOpen D' D'o
  have qF : (τ q,(0:SpaceModel))∈F.source := ⟨F₀Q,D'q⟩
  have eval (x : ℝ×SpaceModel) (X : x∈F.source) : F x=Φ (P x) := (read₀ x X.1).2.2
  refine ⟨F,qF,?_ ,?_,?_,?_,?_⟩
  · rw [eval _ qF]
    change Φ (f 0,τ q-τ (f 0))=q
    rw [f0,sub_self,zero q qA]
  · intro x X
    let y := F.symm x
    have Y : y∈F.source := F.map_target X
    have E : F y=x := F.right_inv X
    rw [←E,eval y Y]
    exact (run (P y).1 Y.2.2.1 (P y).2 (Ioo_subset_Icc_self Y.2.2.2)).1
  · rw [E₀] at FSI
    exact FSI
  · rw [f0] at LD
    exact ⟨L,LD⟩
  · intro x X
    have PC := PD.contDiffAt (A'o.mem_nhds X.2.1)
    have Bx : P x∈B := X.2.2
    have S' := (ΦS.contDiffAt (Bo.mem_nhds Bx)).comp x PC
    have eventual : F=ᶠ[𝓝 x] Φ∘P := (F.open_source.eventually_mem X).mono eval
    refine ⟨(read₀ x X.1).2.1,S'.congr_of_eventuallyEq eventual,?_⟩
    have T' : HasDerivAt (fun t : ℝ=>t-τ (f x.2)) 1 x.1 := (hasDerivAt_id x.1).sub_const _
    have G := ((run (P x).1 Bx.1 (P x).2 (Ioo_subset_Icc_self Bx.2)).2.1).scomp x.1 T'
    have V' : HasDerivAt (fun t=>Φ (P (t,x.2))) (Z (Φ (P x))) x.1 := by
      simpa only [P,Function.comp_def,one_smul] using G
    rw [eval x X]
    apply V'.congr_of_eventuallyEq
    exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually eventual

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_first_true_temporal_clock_builds_its_genuine_product_with_original_vertical_and_full_center_jet
