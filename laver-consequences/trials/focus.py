"""Prepare a reduced dependency build inside a disposable copy of Hu's pinned tree."""
from pathlib import Path
import shutil

root = Path("LTF/GROWTH")
shutil.copyfile(Path(__file__).with_name("GroundPeriod.lean"), root/"GroundPeriod.lean")
# The only use of the TrialZero import here is the positive test at exponent 0.
# Prove this directly by ground verification. The type of Least.zero is unchanged.
path = root/"Period.lean"
text = path.read_text()
text = text.replace("import LTF.TOP3.TrialZero", "import LTF.GROWTH.GroundPeriod")
i = text.index("  obtain", text.index("theorem Least.zero "))
j = text.index("    (by rw [numeral 0]", i)
path.write_text(text[:i]+"""  have hit : Hit (num 0 : M) (num 1) :=
    LocalTrial.ground (by decide) (by
      unfold Laver.period
      obtain ⟨r,_,e⟩ := Laver.rowPeriod_power 1 1
      rw [e]
      exact Nat.two_pow_pos r)
  exact le_antisymm (h.minimal hit)
"""+text[j:])
# Keep scale selection, the trial predicates and the small-trial construction.
# Remove the later applications to proof transfer and the SmallTrial packaging.
path = root/"Room.lean"
text = path.read_text().replace("import LTF.GROWTH.Assembly","import LTF.GROWTH.Trial")
path.write_text(text[:text.index("theorem smallOfGeometry ")] + "end LTF.GROWTH.Scale\n")
path = root/"Small/Complete.lean"
text = path.read_text()
path.write_text(text[:text.index("\nnamespace LTF.GROWTH\n")])

# The forward comparison needs neither the LT reflection corollary nor
# the converse transfer. Keep Hu's proofs through toEmbeddings verbatim.
def through(module, stop, namespace, omit):
    target = Path('LTF') / (module + '.lean')
    source = target.read_text()
    prefix = source[:source.index(stop)]
    if omit:
        line = 'import LTF.' + omit + '\n'
        assert line in prefix
        prefix = prefix.replace(line, '')
    target.write_text(prefix + 'end LTF.' + namespace + '\n')

through('Transfer/Use', 'theorem withTransfers ', 'Transfer', 'TOPQUOT.Proof')
through('HUGE/Assembly', 'theorem reflectionOf ', 'HUGE', None)
through('HUGE/Replace', 'theorem reflectHuge ', 'HUGE', 'GROWTH.Transfer')
through('Transfer/Forward', 'def inclusion ', 'Transfer', 'Transfer.Remaining')
through('HUGE/Closed', 'theorem reflectionBound ', 'HUGE', None)
# ArInput used to see Checked transitively via TOPQUOT.Proof.
ar = Path('LTF/GROWTH/Witness/ArInput.lean')
ar.write_text('import LTF.I.ReferenceHorn\n' + ar.read_text())
