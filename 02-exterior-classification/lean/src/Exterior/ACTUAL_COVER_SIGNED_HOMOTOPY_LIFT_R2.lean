import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas

open Set
namespace EMClassification

/-- Verify joint continuity of the actual signed lifted action using
one covering homotopy. The magnitude and the sign of the final time
are both allowed to vary in the homotopy parameter space itself. -/
theorem actualCover_signedFlow_continuous_of_clockLifts
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : Y → X) (hcov : IsCoveringMap p) (hp : Continuous p)
    (F : ℝ × X → X) (hF : Continuous F)
    (lift : ℝ × Y → Y)
    (hproj : ∀ t y, p (lift (t,y)) = F (t,p y))
    (hzero : ∀ y, lift (0,y) = y)
    (hpath : ∀ a : ℝ × Y, Continuous
      (fun s : unitInterval => lift ((s : ℝ) * a.1,a.2))) :
    Continuous lift := by
  let H : C(unitInterval × (ℝ × Y), X) :=
    ⟨fun x => F ((x.1 : ℝ) * x.2.1,p x.2.2),
      hF.comp (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_fst.comp continuous_snd)).prodMk
          (hp.comp (continuous_snd.comp continuous_snd)))⟩
  let f : C(ℝ × Y,Y) := ⟨Prod.snd,continuous_snd⟩
  have H0 (a : ℝ × Y) : H (0,a) = p (f a) := by
    change F (((0 : unitInterval) : ℝ)*a.1,p a.2) = p a.2
    simpa [hzero] using (hproj 0 a.2).symm
  let L (x : unitInterval × (ℝ × Y)) : Y := lift ((x.1 : ℝ) * x.2.1,x.2.2)
  have hL : L = hcov.liftHomotopy H f H0 :=
    (hcov.eq_liftHomotopy_iff H0 L).mpr
      ⟨hpath,funext fun x => hproj _ _,fun a => by
        change lift ((0 : ℝ)*a.1,a.2) = a.2
        simpa only [zero_mul] using hzero a.2⟩
  have hC : Continuous L := hL.symm ▸ (hcov.liftHomotopy H f H0).continuous
  have h := hC.comp (continuous_const.prodMk continuous_id :
    Continuous (fun a : ℝ × Y => ((1 : unitInterval),a)))
  simpa [L,Function.comp_def] using h

end EMClassification

#print axioms EMClassification.actualCover_signedFlow_continuous_of_clockLifts
