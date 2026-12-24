import integration_tod3.StationaryRationalJetOn
import integration_tod3.StationaryMixedActualJet

/-! Covariant-coordinate metric family derivatives generated from
one rational expression, with joint angle/space smoothness on its
actual regular parameter patch. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set
open scoped BigOperators ContDiff Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_jetPoly_joint (p : JetPoly E) (n : ℕ∞ω) (x : E) (s : ℝ)
    (h : p.reg n x) : ContDiffAt ℝ n (fun q : ℝ×E=>p.eval q.2 q.1) (s,x) := by
  induction p with
  | chart f =>
    have hf : ContDiffAt ℝ n f x := h
    exact hf.comp (s,x) contDiff_snd.contDiffAt
  | parameter => exact contDiff_fst.contDiffAt
  | add a b ha hb => exact (ha h.1).add (hb h.2)
  | mul a b ha hb => exact (ha h.1).mul (hb h.2)
  | neg a ha => exact (ha h).neg

theorem actual_jetRat_joint (r : JetRat E) (D : JetPoly E) (n : ℕ∞ω) (x : E) (s : ℝ)
    (h : r.reg n x) (hD : D.reg n x) (D0 : D.eval x s≠0) :
    ContDiffAt ℝ n (fun q : ℝ×E=>r.eval D q.2 q.1) (s,x) := by
  induction r with
  | poly p => exact actual_jetPoly_joint p n x s h
  | denInv => exact (actual_jetPoly_joint D n x s hD).inv D0
  | add a b ha hb => exact (ha h.1).add (hb h.2)
  | mul a b ha hb => exact (ha h.1).mul (hb h.2)
  | neg a ha => exact (ha h).neg

theorem actual_ratJetOn_joint (D : JetPoly E) (U : Set E) (n : ℕ∞ω) (f : E→ℝ→ℝ)
    (hU : IsOpen U) (hD : ∀ x∈U,D.reg n x) (hf : RationalJetOn D U n f)
    (x : E) (s : ℝ) (hx : x∈U) (D0 : D.eval x s≠0) :
    ContDiffAt ℝ n (fun q : ℝ×E=>f q.2 q.1) (s,x) := by
  obtain ⟨r,hr,he⟩ := hf
  have hB : ContDiffAt ℝ n (fun q : ℝ×E=>r.eval D q.2 q.1) (s,x) :=
    actual_jetRat_joint r D n x s (hr x hx) (hD x hx) D0
  have hne : ∀ᶠ q : ℝ×E in 𝓝 (s,x),D.eval q.2 q.1≠0 :=
    (actual_jetPoly_joint D n x s (hD x hx)).continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds D0)
  have hh : ∀ᶠ q : ℝ×E in 𝓝 (s,x),q.2∈U := continuous_snd.continuousAt.eventually (hU.mem_nhds hx)
  have Eeq : (fun q : ℝ×E=>f q.2 q.1)=ᶠ[𝓝 (s,x)] (fun q=>r.eval D q.2 q.1) := by
    filter_upwards [hh,hne] with q hq hN
    exact he q.2 hq q.1 hN
  exact hB.congr_of_eventuallyEq Eeq

theorem actual_ratJet_Christoffel_family (D : JetPoly SpaceTimeModel) (U : Set SpaceTimeModel)
    (n : ℕ∞ω) (g : ℝ→Cov2) (hU : IsOpen U) (hD : ∀ x∈U,D.reg (n+1) x)
    (hg : ∀ i j,RationalJetOn D U (n+1) (fun x s=>g s x i j))
    (hgInv : ∀ i j,RationalJetOn D U n (fun x s=>((g s x)⁻¹) i j)) (a i j : Ix4) :
    RationalJetOn D U n (fun x s=>christoffel (g s) x a i j) := by
  have hd (d b c : Ix4) :
      RationalJetOn D U n (fun x s=>chartPartial (fun y=>g s y b c) x d) :=
    actual_ratJetOn_spatial D U n (fun x s=>g s x b c) (eAxis d) hU hD (hg b c)
  unfold christoffel
  simp only [div_eq_mul_inv]
  exact actual_ratJetOn_mul D U n (actual_ratJetOn_sum D U n Finset.univ _ (fun b _=>
    actual_ratJetOn_mul D U n (hgInv a b) (actual_ratJetOn_sub D U n
      (actual_ratJetOn_add D U n (hd i b j) (hd j b i)) (hd b i j))))
      (actual_ratJetOn_const D U n ((2:ℝ)⁻¹))

theorem actual_ratJet_Ricci_family (D : JetPoly SpaceTimeModel) (U : Set SpaceTimeModel)
    (n : ℕ∞ω) (g : ℝ→Cov2) (hU : IsOpen U) (hD : ∀ x∈U,D.reg (n+1) x)
    (hΓ : ∀ a i j,RationalJetOn D U (n+1) (fun x s=>christoffel (g s) x a i j)) (i j : Ix4) :
    RationalJetOn D U n (fun x s=>ricci (g s) x i j) := by
  have Γ (a b c : Ix4) : RationalJetOn D U n (fun x s=>christoffel (g s) x a b c) :=
    actual_ratJetOn_mono D U (n+1) n _ (by simp) (hΓ a b c)
  have hΓd (d a b c : Ix4) : RationalJetOn D U n
      (fun x s=>chartPartial (fun y=>christoffel (g s) y a b c) x d) :=
    actual_ratJetOn_spatial D U n _ (eAxis d) hU hD (hΓ a b c)
  unfold ricci
  exact actual_ratJetOn_sum D U n Finset.univ _ (fun k _=>
    actual_ratJetOn_add D U n (actual_ratJetOn_sub D U n (hΓd k k i j) (hΓd j k i k))
      (actual_ratJetOn_sum D U n Finset.univ _ (fun l _=>
        actual_ratJetOn_sub D U n (actual_ratJetOn_mul D U n (Γ k k l) (Γ l i j))
          (actual_ratJetOn_mul D U n (Γ k j l) (Γ l i k)))))

#print axioms actual_ratJetOn_joint
#print axioms actual_ratJet_Christoffel_family
#print axioms actual_ratJet_Ricci_family
end
end EMClassification.Tod3.StationaryTransform

