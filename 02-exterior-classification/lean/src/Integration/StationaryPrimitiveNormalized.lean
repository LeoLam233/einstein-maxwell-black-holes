import integration_tod3.StationaryPrimitiveGauge
import integration_tod3.StationaryPrimitiveSmooth

/-! The actual smooth stationary primitive in a true time-flow box.
The box is assumed closed under its time-zero projection, and Θ
and D are invariant on its actual fibres. Normalize the time slot
by an exact scalar adjustment, preserving the original exterior
derivative. -/
namespace EMClassification.Tod3.StationaryPrimitive
open Filter MeasureTheory Set
open scoped Topology ContDiff Interval
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem actual_normalized_stationary_theta_primitive
    (U : Set E) (hU : IsOpen U) (hConv : Convex ℝ U) (o T : E) (ho : o∈U)
    (τ : E→L[ℝ] ℝ) (hτ : τ T=1) (τo : τ o=0)
    (B : E→TwoCLM E) (D : E→ℝ)
    (regB : ContDiffOn ℝ ∞ B U) (regD : ContDiffOn ℝ ∞ D U)
    (basicU : ∀ x∈U,gaugeTimeProjection τ T x∈U)
    (basicB : ∀ x∈U,B x=B (gaugeTimeProjection τ T x))
    (basicD : ∀ x∈U,D x=D (gaugeTimeProjection τ T x))
    (hs : ∀ x∈U,∀ u v,B x u v= -B x v u)
    (hc : ∀ x∈U,∀ a b c,fderiv ℝ B x a b c+fderiv ℝ B x b c a+fderiv ℝ B x c a b=0)
    (hT : ∀ x∈U,B x T=fderiv ℝ D x) :
    ∃ w : E→E→L[ℝ] ℝ,ContDiffOn ℝ ∞ w U ∧
      ∀ x∈U,w x T=1-D x ∧ (∀ u v,fderiv ℝ w x u v-fderiv ℝ w x v u=B x u v) ∧
        fderiv ℝ w x T=0 := by
  let Q := gaugeTimeProjection τ T
  let W := actualRadialOne B o
  let ψ : E→ℝ := fun x=>1-D x-W x T
  let w := timeNormalizedPrimitive W τ ψ
  have reg1 : ContDiffOn ℝ 1 B U := regB.of_le (by simp)
  have wS : ContDiffOn ℝ ∞ W U := actualRadialOne_smooth B o U hU hConv ho regB
  have wC := actual_local_two_form_Poincare B U o hU hConv ho reg1 hs hc
  have hProjO : Q o=o := by rw [show Q o=gaugeTimeProjection τ T o from rfl,
    gaugeTimeProjection_slot,τo,zero_smul,sub_zero]
  have hRay (x : E) (t : ℝ) : Q (thetaRay o x t)=thetaRay o (Q x) t := by
    unfold thetaRay
    simp only [map_add,map_smul,map_sub,hProjO]
  have WC (x : E) (hx : x∈U) : IntervalIntegrable (thetaKernel B o x) volume (0:ℝ) 1 := by
    have hK := (thetaKernel_joint_regular B o U reg1).continuousOn
    have hcont : ContinuousOn (thetaKernel B o x) (Icc (0:ℝ) 1) :=
      hK.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht=>thetaRay_convex U hConv o x ho hx t ht)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have Wslot (x : E) (hx : x∈U) : W x T=W (Q x) T := by
    refine actual_radial_time_is_basic B o x T τ (WC x hx) (WC (Q x) (basicU x hx)) ?_ ?_
    · intro t ht
      rw [basicB _ (thetaRay_convex U hConv o x ho hx t ht),←hRay]
    · intro t ht
      have e := hs _ (thetaRay_convex U hConv o x ho hx t ht) T T
      linarith
  have ψreg : ContDiffOn ℝ ∞ ψ U := by
    have R := (ContinuousLinearMap.apply ℝ ℝ T).contDiff.comp_contDiffOn wS
    exact (contDiffOn_const.sub regD).sub R
  have ψbasic (x : E) (hx : x∈U) : ψ x=ψ (Q x) := by
    unfold ψ
    rw [basicD x hx,Wslot x hx]
  have wReg : ContDiffOn ℝ ∞ w U := by
    have H : ContDiffOn ℝ ∞ (fun y=>τ y*ψ y) U := τ.contDiff.contDiffOn.mul ψreg
    have HR : ContDiffOn ℝ ∞ (fderiv ℝ (fun y=>τ y*ψ y)) U :=
      H.fderiv_of_isOpen hU (by simp)
    exact wS.add HR
  have ψD (x : E) (hx : x∈U) : DifferentiableAt ℝ ψ x :=
    ((ψreg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have timeSlot (x : E) (hx : x∈U) : w x T=1-D x := by
    have Eψ : ψ =ᶠ[𝓝 x] (fun y=>ψ (Q y)) :=
      (show ∀ᶠ y in 𝓝 x,y∈U from hU.mem_nhds hx).mono ψbasic
    have Zψ := actual_basic_derivative_through_projection τ ψ x T hτ (ψD _ (basicU x hx)) Eψ
    exact actual_time_normalization_exact W τ D ψ x T hτ (ψD x hx) Zψ rfl
  have curlSlot (x : E) (hx : x∈U) (u v : E) :
      fderiv ℝ w x u v-fderiv ℝ w x v u=B x u v := by
    have hdW := (wC x hx).1
    have hdψ : ContDiffAt ℝ 2 ψ x := ((ψreg x hx).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    exact (actual_time_normalization_same_curl W τ ψ x u v hdW hdψ).trans ((wC x hx).2 u v)
  refine ⟨w,wReg,fun x hx=>⟨timeSlot x hx,curlSlot x hx,?_⟩⟩
  have Wd : DifferentiableAt ℝ w x :=
    ((wReg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have Dd : DifferentiableAt ℝ D x :=
    ((regD x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have Etime : (fun y=>w y T)=ᶠ[𝓝 x] (fun y=>1-D y) :=
    (show ∀ᶠ y in 𝓝 x,y∈U from hU.mem_nhds hx).mono timeSlot
  have hA := ((ContinuousLinearMap.apply ℝ ℝ T).hasFDerivAt.comp x Wd.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>w y T) x = _ at hA
  have h0 : HasFDerivAt (fun y=>1-D y) (0-fderiv ℝ D x) x :=
    (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).sub Dd.hasFDerivAt
  rw [Etime.fderiv_eq,h0.fderiv] at hA
  ext v
  have hJ : fderiv ℝ w x v T= -(fderiv ℝ D x v) := by
    simpa only [sub_apply,zero_apply,zero_sub,neg_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using (congrArg (fun P : E→L[ℝ] ℝ=>P v) hA).symm
  have hh := curlSlot x hx T v
  rw [hJ,hT x hx] at hh
  change fderiv ℝ w x T v=0
  linarith

#print axioms actual_normalized_stationary_theta_primitive
end
end EMClassification.Tod3.StationaryPrimitive

