import C30RTod5EachActualCofinalFilledDoubleRetainsItsOwnChosenOriginalCausalRimAndItsWholeSignedNativeConnectingBandsR4
import C30RTod5TheLongActualCausalBandKeepsTheUnclippedPhysicalPhaseOnItsOriginalPagesAndTheIdenticalRoundedPhaseInItsCapR3

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff Function
noncomputable section
set_option autoImplicit false

variable {Q I E:Type*}[TopologicalSpace Q][NormedAddCommGroup E][NormedSpace ℝ E]
  {Y J:I→Type*}[∀i,TopologicalSpace (Y i)]

/-- Reuse the actual chosen long band, including at its signed join.
The unclipped speed coordinate is the signed coordinate precisely
on the real open terminal room, wherever the absolute true
physical gap is smaller than one. Thus an independently chosen
angular subroom is not a second physical band or a second log. -/
theorem c30rTod5_the_genuine_long_original_band_keeps_its_true_unclipped_radius_and_angular_derivative_on_every_actual_terminal_open_germ
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a b₀ b c h:I→ℝ)
    (earlier:∀i,a i<b₀ i)(target:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
    (φ:I→ℝ→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
    (price:∀i,StrictAnti (φ i) ∧ φ i (b i)=1 ∧ (p i).source=Ioi (b i))
    (P:∀i,C30RTod5PhysicalLongRadialBand (φ i) (p i) (b₀ i) (b i) (c i))
    (θ:∀i,J i→OpenPartialHomeomorph (Y i) E)
    (K:Set Q)(d:K→ℝ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts d Q (Σi,J i) E)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)
    (src:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (rd:∀j x,x∈(A.terminal j).source→((A.terminal j x).1.val,(A.terminal j x).2)=c30rTod5PhysicalRimChart e p θ j x.val)
    (G:∀i,ℝ×Y i→ActualFillingDouble d)(O:∀i,Opens (ℝ×Y i))
    (read:∀i z,z∈O i→
      let A:=(P i).ψ (h i)*(1-2*z.1)
      |A|<1 ∧ (G i z).val.2.val=(e i).symm ((P i).extended.symm |A|,z.2) ∧
      (G i z).val.1=(if 0≤A then 1 else -1)*min 1 ((P i).factor*|A|)):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let ξ(i:I)(v:ℝ):ℝ:=(P i).factor*((P i).ψ (h i)*(1-2*v))
    (∀i,ContDiff ℝ ∞ (ξ i)) ∧
    (∀i z,z∈O i→(G i z).val.2.val∈(e i).source ∧ ((e i) (G i z).val.2.val).2=z.2) ∧
    ∀i (j:J i) z,z∈O i→|ξ i z.1|<1→z.2∈(θ i j).source→
      G i z∈(C.chart (.inr ⟨i,j⟩)).source ∧
      C.chart (.inr ⟨i,j⟩) (G i z)=L (ξ i z.1,θ i j z.2):=by
  intro C ξ
  let longCoord : ∀ i, ℝ × Y i → ℝ := fun i z => (P i).ψ (h i)*(1-2*z.1)
  let oldDepth : ∀ i, ℝ × Y i → ℝ := fun i z => (P i).extended.symm |longCoord i z|
  have whole(i:I)(z:ℝ×Y i)(Z:z∈O i):
      (G i z).val.2.val∈(e i).source ∧ e i (G i z).val.2.val=(oldDepth i z,z.2) :=by
    obtain ⟨within,A,_⟩:=read i z Z
    have H:(oldDepth i z,z.2)∈(e i).target:=by
      rw [target i]
      exact ⟨(earlier i).trans ((P i).read _ ⟨abs_nonneg _,within⟩).2.1.1,mem_univ _⟩
    change (G i z).val.2.val=(e i).symm (oldDepth i z,z.2) at A
    rw [A]
    exact ⟨(e i).map_target H,(e i).right_inv H⟩
  refine ⟨fun i=>by dsimp [ξ];fun_prop,?_,?_⟩
  · intro i z Z
    refine ⟨(whole i z Z).1,?_⟩
    rw [(whole i z Z).2]
  intro i j z Z wide ys
  obtain ⟨uz,_,signed⟩:=read i z Z
  have eq:(e i) (G i z).val.2.val=(oldDepth i z,z.2):=(whole i z Z).2
  have clip:|ξ i z.1|=(P i).factor*|longCoord i z|:=by
    change |(P i).factor*longCoord i z|=_
    rw [abs_mul,abs_of_pos (P i).positiveFactor]
  have hDepth:b i<oldDepth i z:=
    ((P i).sameShort _ ⟨abs_nonneg _,uz⟩ (clip ▸ wide)).1
  have xA:(G i z).val.2∈(A.terminal ⟨i,j⟩).source:=by
    rw [src]
    change (G i z).val.2.val∈(e i).source ∧
      e i (G i z).val.2.val∈(p i).source×ˢ(θ i j).source
    rw [eq,(price i).2.2]
    exact ⟨(whole i z Z).1,hDepth,ys⟩
  have xc:G i z∈(C.chart (.inr ⟨i,j⟩)).source:=by
    change G i z∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr ⟨i,j⟩)).source
    rw [A.closedWrittenDoubleCover.repackNativeChart_source]
    exact xA
  have sx:(G i z).val.1=ξ i z.1:=by
    have val:(G i z).val.1=(if 0≤longCoord i z then (1:ℝ) else -1)*min 1 ((P i).factor*|longCoord i z|):=signed
    have clipL:(P i).factor*|longCoord i z|≤1:=clip ▸ wide.le
    change (G i z).val.1=(P i).factor*longCoord i z
    rw [val,min_eq_right clipL]
    by_cases H:0≤longCoord i z
    · rw [if_pos H,one_mul,abs_of_nonneg H]
    · rw [if_neg H,abs_of_neg (lt_of_not_ge H)]
      ring
  have θread:(A.terminal ⟨i,j⟩ (G i z).val.2).2=θ i j z.2:=by
    have got:=congrArg Prod.snd (rd ⟨i,j⟩ (G i z).val.2 xA)
    change _=θ i j ((e i) (G i z).val.2.val).2 at got
    rw [eq] at got
    exact got
  refine ⟨xc,?_⟩
  change L ((G i z).val.1,(A.terminal ⟨i,j⟩ (G i z).val.2).2)=_
  rw [sx,θread]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_long_original_band_keeps_its_true_unclipped_radius_and_angular_derivative_on_every_actual_terminal_open_germ
