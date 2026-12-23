"""Check local NDK discovery using synthetic directories only."""
import os
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch


class NdkSelectionTest(unittest.TestCase):
    def setUp(self):
        self.build = runpy.run_path(str(Path(__file__).with_name("build.py")))
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.sdk = Path(temp.name)
        self.env = patch.dict(os.environ, {"ANDROID_HOME": str(self.sdk)}, clear=True)
        self.env.start()
        self.addCleanup(self.env.stop)

    def add_ndk(self, revision):
        root = self.sdk / "ndk" / revision
        clang = root / "toolchains/llvm/prebuilt/host/bin/aarch64-linux-android23-clang"
        clang.parent.mkdir(parents=True)
        clang.touch()
        (root / "source.properties").write_text(f"Pkg.Revision = {revision}\n")
        return clang

    def selected(self):
        return self.build["compiler"]("arm64")

    def test_highest_available_revision_with_compiler(self):
        self.add_ndk("27.2.900")
        newest = self.add_ndk("27.2.1000")
        (self.sdk / "ndk/28.0.1000").mkdir()
        self.assertEqual(self.selected(), newest)

    def test_explicit_ndk_takes_priority(self):
        pinned = self.add_ndk("26.0.900")
        self.add_ndk("27.0.1000")
        os.environ["ANDROID_NDK_HOME"] = str(self.sdk / "ndk/26.0.900")
        self.assertEqual(self.selected(), pinned)


if __name__ == "__main__":
    unittest.main()
